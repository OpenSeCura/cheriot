(*
 * Copyright 2026 Google LLC
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

(*
1. INSTRUCTION GROUPS
-------------------------------------------------------------------------------
Immediate Formats:
  * simm12          : 12-bit sign-extended immediate (arithmetic, loads & CJALR offsets)
  * store_imm       : 12-bit sign-extended immediate (stores)
  * zimm12          : 12-bit zero-extended immediate (CSetBoundsImm)
  * uimm20          : 20-bit sign-extended upper immediate shifted left 12 bits (LUI)
  * uimm20_11       : 20-bit sign-extended upper immediate shifted left 11 bits
                      (CHERIoT AUIPCC / AUICGP format)
  * bimm12          : 12-bit sign-extended branch offset
                      (weird concatenation for branches with LSB 0)
  * jimm20          : 20-bit sign-extended jump offset
                      (another weird concatenation for JAL with LSB 0)
  * shamt           : 5-bit shift amount
  * zimm5           : 5-bit zero-extended immediate (CSR manipulations)

Miscellaneous:
  * isCompressed    : Whether the current instruction is compressed or not

Branch
* BEQ rs1, rs2, bimm12
* BNE rs1, rs2, bimm12
* BLT rs1, rs2, bimm12
* BGE rs1, rs2, bimm12
* BLTU rs1, rs2, bimm12
* BGEU rs1, rs2, bimm12
    Implicit Read : pcc
    Implicit Write: pcc.addr, pcc.tag
    Functional Units:
      a) AdderBeforeBoundsCheck (computing branch target address PC + bimm12)
      b) ComparatorGeneral (evaluating branch condition)
      c) AdderBeforeRepCheck (computing representable upper limit address pcc.base + {1 << pcc.exp, 9'b0})
      d) ComparatorTopOrRep (checking representable upper limit
                             AdderBeforeBoundsCheck <= AdderBeforeRepCheck)
      e) ComparatorBase (checking representable lower limit AdderBeforeBoundsCheck >= pcc.base)
      f) AddrBoundsCheck (ands the two comparator outputs and checks unsealed pcc)
      g) ControlFlow (creates CfPayload from AddrBoundsCheck, AdderBeforeBoundsCheck and ComparatorGeneral.cond)

Cjal
* CJAL cd, jimm20
    Implicit Read : pcc, mie (in executeNonSequential when cd = c1 / cra)
    Implicit Write: pcc.addr, pcc.tag
    Note: executeNonSequential seals cOType of link capability when cd = c1 / cra
    Functional Units:
      a) AdderBeforeBoundsCheck (computing jump target address PC + jimm20)
      b) AdderToOutput (computing return link address PC + 2 / PC + 4)
      c) AdderBeforeRepCheck (computing representable upper limit address pcc.base + {1 << pcc.exp, 9'b0})
      d) ComparatorTopOrRep (checking representable upper limit
                             AdderBeforeBoundsCheck <= AdderBeforeRepCheck)
      e) ComparatorBase (checking representable lower limit AdderBeforeBoundsCheck >= pcc.base)
      f) AddrBoundsCheck (ands the two comparator outputs and checks unsealed pcc)
      g) ControlFlow (creates CfPayload from AddrBoundsCheck and AdderBeforeBoundsCheck)

AuiCgp/AuiPcc
* AUICGP cd, uimm20_11
    Implicit Read : c3 / CGP
* AUIPCC cd, uimm20_11
    Implicit Read : pcc
    Functional Units:
      a) AdderBeforeBoundsCheck (address calculation pcc.addr / cs1.addr + uimm20_11)
      b) AdderBeforeRepCheck (computing representable upper limit address base + {1 << exp, 9'b0})
      c) ComparatorTopOrRep (checking representable upper limit
                             AdderBeforeBoundsCheck <= AdderBeforeRepCheck)
      d) ComparatorBase (checking representable lower limit AdderBeforeBoundsCheck >= base)
      e) AddrBoundsCheck (ands the two comparator outputs and checks unsealed pcc/cs1)

CIncAddr
* CIncAddr cd, cs1, rs2
* CIncAddrImm cd, cs1, simm12
    Functional Units:
      a) AdderBeforeBoundsCheck (address calculation cs1.addr + rs2 / simm12)
      b) AdderBeforeRepCheck (computing representable upper limit address cs1.base + {1 << cs1.exp, 9'b0})
      c) ComparatorTopOrRep (checking representable upper limit
                             AdderBeforeBoundsCheck <= AdderBeforeRepCheck)
      d) ComparatorBase (checking representable lower limit AdderBeforeBoundsCheck >= cs1.base)
      e) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs1)

CSetAddr
* CSetAddr cd, cs1, rs2
    Functional Units:
      a) AdderBeforeRepCheck (computing representable upper limit address cs1.base + {1 << cs1.exp, 9'b0})
      b) ComparatorTopOrRep (checking representable upper limit cs2.addr <= AdderBeforeRepCheck)
      c) ComparatorBase (checking representable lower limit cs2.addr >= cs1.base)
      d) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs1)

Cjalr
* CJALR cd, cs1, simm12
    Implicit Read : pcc, mie (in executeNonSequential when cd = c1 / cra)
    Implicit Write: pcc, mie (in executeNonSequential when jumping to a valid sealed non-Ih sentry)
    Note: executeNonSequential seals cOType of link capability when cd = c1 / cra
    Note: This doesn't generate exceptions; just clears tag.
    Note: AdderBeforeBoundsCheck clears bit 0 of the jump target (cs1.addr + simm12) when clearLsb is set
    Functional Units:
      a) AdderBeforeBoundsCheck (computing jump target address (cs1.addr + simm12) & ~1 with clearLsb)
      b) AdderToOutput (computing return link address PC + 2 / PC + 4)
      c) AdderBeforeRepCheck (computing representable upper limit address cs1.base + {1 << cs1.exp, 9'b0})
      d) ComparatorTopOrRep (checking representable upper limit
                             AdderBeforeBoundsCheck[31:0] < AdderBeforeRepCheck)
      e) ComparatorBase (checking representable lower limit AdderBeforeBoundsCheck[31:0] >= cs1.base)
      f) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs1)
      g) CjalrUnit (sentry legality / unsealing check; uses AddrBoundsCheck for unsealed cs1,
                    and requires imm == 0 and cs1.addr[0] == 0 for sealed sentries)
      h) ControlFlow (creates CfPayload from CjalrUnit.tag, CjalrUnit.ecap, CjalrUnit.interruptStatus and AdderBeforeBoundsCheck)

CTestSubset
* CTestSubset rd, cs1, cs2
    Functional Units:
      a) ComparatorTopOrRep (checking top cs2.top <= cs1.top)
      b) ComparatorBase (checking base cs2.base >= cs1.base)
      c) CapSubset (validates top >= top2 AND base2 >= base AND permissions)

CSetBounds
* CSetBounds cd, cs1, rs2
* CSetBoundsExact cd, cs1, rs2
* CSetBoundsRoundDown cd, cs1, rs2
* CSetBoundsImm cd, cs1, zimm12
    Functional Units:
      a) AdderBeforeBoundsCheck (computing non-wrapping 33-bit requested top address cs1.addr + rs2 / zimm12)
      b) Bounds (computing compressed bounds Bounds.base, Bounds.top, Bounds.cE)
      c) ComparatorTopOrRep (verifying requested top AdderBeforeBoundsCheck[32:0] <= cs1.top)
      d) ComparatorBase (verifying requested base >= cs1.base)
      e) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs1)
      f) BoundsTag (checking if bounds are exact when CSetBoundsExact is used)

Seal
* CSeal cd, cs1, cs2
    Functional Units:
      a) SealerUnsealer (computing sealed capability metadata)
      b) ComparatorTopOrRep (checking top cs1.addr/cs1.otype < cs2.top)
      c) ComparatorBase (checking base cs1.addr/cs1.otype >= cs2.base)
      d) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs2)

Unseal
* CUnseal cd, cs1, cs2
    Functional Units:
      a) SealerUnsealer (computing unsealed capability metadata; rejects executable sentries)
      b) ComparatorTopOrRep (checking top cs1.addr/cs1.otype < cs2.top)
      c) ComparatorBase (checking base cs1.addr/cs1.otype >= cs2.base)
      d) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs2)

Load
* LB rd, simm12(cs1)
* LH rd, simm12(cs1)
* LW rd, simm12(cs1)
* LBU rd, simm12(cs1)
* LHU rd, simm12(cs1)
* LC cd, simm12(cs1)
    Can cause exceptions
    Functional Units:
      a) AdderBeforeBoundsCheck (memory address cs1.addr + simm12 -> routed to dstValue.addr)
      b) AdderAccessEnd (exclusive end of the access AdderBeforeBoundsCheck + 2^memSize, without wrapping)
      c) ComparatorTopOrRep (checking top AdderAccessEnd <= cs1.top)
      d) ComparatorBase (checking base AdderBeforeBoundsCheck >= cs1.base)
      e) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs1)
      f) DataMem (outputs memory operation info: memSize and LoadOp {isUnsigned, isLM, isLG, isMC})
      g) Exception (outputs exception if bounds/tag/permission/alignment violation)

Store
* SB rs2, store_imm(cs1)
* SH rs2, store_imm(cs1)
* SW rs2, store_imm(cs1)
* SC cs2, store_imm(cs1)
    Can cause exceptions
    Functional Units:
      a) AdderBeforeBoundsCheck (memory address cs1.addr + store_imm -> routed to dstValue.addr)
      b) AdderAccessEnd (exclusive end of the access AdderBeforeBoundsCheck + 2^memSize, without wrapping)
      c) ComparatorTopOrRep (checking top AdderAccessEnd <= cs1.top)
      d) ComparatorBase (checking base AdderBeforeBoundsCheck >= cs1.base)
      e) AddrBoundsCheck (ands the two comparator outputs and checks unsealed cs1)
      f) EncodeCap (compresses cs2.ecap into cs2.cap for storing)
      g) DataMem (outputs memory operation info: memSize and Store {tag, cap, addr})
      h) Exception (outputs exception if bounds/tag/permission/alignment violation)

MulDiv
* MUL cd, cs1, cs2
* MULH cd, cs1, cs2
* MULHSU cd, cs1, cs2
* MULHU cd, cs1, cs2
* DIV cd, cs1, cs2
* DIVU cd, cs1, cs2
* REM cd, cs1, cs2
* REMU cd, cs1, cs2
    Functional Units:
      a) MulDiv (outputs MulDiv operation info)

AddSub
* ADD rd, rs1, rs2
* SUB rd, rs1, rs2
* ADDI rd, rs1, simm12
* CSub rd, cs1, cs2
    Functional Units:
      a) AdderToOutput (arithmetic calculation)

CGetLen
* CGetLen rd, cs1
    Functional Units:
      a) AdderToOutput (length calculation: cs1.top - cs1.base)
      b) Saturater (saturating length to 2^32-1)

Slt
* SLT rd, rs1, rs2
* SLTU rd, rs1, rs2
* SLTI rd, rs1, simm12
* SLTIU rd, rs1, simm12
    Functional Units:
      a) ComparatorGeneral (integer set less than comparison)

CSetEqual
* CSetEqual rd, cs1, cs2
    Functional Units:
      a) ComparatorGeneral (compares cs1.addr == cs2.addr)
      b) CapEq (validates addr == addr2 AND ecap == ecap2 AND tag equal)

Shift
* SLL rd, rs1, rs2
* SRL rd, rs1, rs2
* SRA rd, rs1, rs2
* SLLI rd, rs1, shamt
* SRLI rd, rs1, shamt
* SRAI rd, rs1, shamt
    Functional Units:
      a) Shifter

Logical
* AND rd, rs1, rs2
* OR rd, rs1, rs2
* XOR rd, rs1, rs2
* ANDI rd, rs1, simm12
* ORI rd, rs1, simm12
* XORI rd, rs1, simm12
    Functional Units:
      a) Logical

Cram
* CRAM rd, rs1
    Functional Units:
      a) Bounds (representable alignment mask)

Crrl
* CRRL rd, rs1
    Functional Units:
      a) Bounds (computing representable rounded length)

CAndPerm
* CAndPerm cd, cs1, rs2
    Functional Units:
      a) CAndPerm

Csr
* CSRRW rd, csr, rs1
* CSRRS rd, csr, rs1
* CSRRC rd, csr, rs1
* CSRRWI rd, csr, zimm5
* CSRRSI rd, csr, zimm5
* CSRRCI rd, csr, zimm5
    Note: Decode can cause exceptions for accessing certain CSRs if no ASR
    Note: CSRRS/RC[I] with a zero rs1/zimm5 field only read; ScrCsr_Write gates the write
    Note: A write to mip changes only MSIP; a write to mie keeps only bit 0
    Note: CSR read, GPR writeback of old CSR value, and CSR write happen in executeNonSequential
    Functional Units:
      a) ScrCsr (creates ScrCsrPayload with CSR operation info and operand)

Scr
* CSpecialRw cd, cSpecial, cs1
    Implicit Read : pcc.perms
    Note: Decoder will cause exceptions if no ASR
    Note: ScrSanitizer will untag invalid capability, but not overwrite ecap
    Note: ScrSanitizer checks for LSB = 1'b0 for MePcc, Mtcc, MiPcc and Mitcc
    Note: ScrCsr also clears the LSB of the address written to MePcc, Mtcc, MiPcc and Mitcc, so the
          PCC loaded from them by a trap, an interrupt, mret or MiRet is always even
    Note: cs1 = c0 makes this a pure read; ScrCsr_Write gates the write
    Note: Decode raises IllegalInst on a write to any read-only SCR
    Note: SCR read, GPR writeback of old SCR value, and SCR write happen in executeNonSequential
    Functional Units:
      a) ScrSanitizer (check if the last LSB bit is 0 for certain SCR writes)
      b) ScrCsr (creates ScrCsrPayload with SCR write info using ScrSanitizer tag; clears the LSB for MePcc/Mtcc/MiPcc/Mitcc)

Lui
* LUI rd, uimm20
    Functional Units:
      None (direct immediate routing)

CGetPerm
* CGetPerm rd, cs1
    Functional Units:
      None (direct field extraction)

CGetType
* CGetType rd, cs1
    Functional Units:
      None (direct field extraction)

CGetBase
* CGetBase rd, cs1
    Functional Units:
      a) Saturater (saturating cs1.base to 2^32-1)

CGetTag
* CGetTag rd, cs1
    Functional Units:
      None (direct field extraction)

CGetAddr
* CGetAddr rd, cs1
    Functional Units:
      None (direct field extraction)

CGetHigh
* CGetHigh rd, cs1
    Functional Units:
      a) EncodeCap (computing compressed Cap from cs1.ecap)

CGetTop
* CGetTop rd, cs1
    Functional Units:
      a) Saturater (saturating cs1.top to 2^32-1)

CSetHigh
* CSetHigh cd, cs1, rs2
    Functional Units:
      a) DecodeCap (computing full ECap from rs2 (as Cap) and cs1.addr)

CClearTag
* CClearTag cd, cs1
    Functional Units:
      None (direct tag clearing)

CMove
* CMove cd, cs1
    Functional Units:
      None (direct register copy)

ECall
* ECALL
    Implicit Read : MTCC, pcc
    Implicit Write: MEPCC, pcc, mcause (8)
    Note: Will cause exception
    Functional Units:
      a) Exception (outputs exception with cause EXC_ECallM)
      b) NonMemException (outputs isNonMemException)

EBreak
* EBREAK
    Implicit Read : MTCC, pcc
    Implicit Write: MEPCC, pcc, mcause (3)
    Note: Will cause exception
    Functional Units:
      a) Exception (outputs exception with cause EXC_Breakpoint)
      b) NonMemException (outputs isNonMemException)

Mret
* MRET
* MIRET (interrupt return; the SRET encoding)
    Implicit Read : MEPCC (MRET), MIPCC (MIRET), pcc.perms (in executeNonSequential)
    Implicit Write: pcc, mie := 1 and mip.MSIP := 0 (MIRET) (in executeNonSequential)
    Note: Decoder will cause exceptions if no ASR
    Note: MRET leaves mie unchanged
    Note: MEPCC/MIPCC read, mie/mip update, and nextPcc computation happen in executeNonSequential
    Functional Units:
      a) ControlFlow (creates CfPayload with Mret op; isMiRet tells MIRET from MRET)

Fence
* FENCE
* FENCE.I
* FENCE.TSO
    Functional Units:
      a) DataMem (outputs fence operation info)

-------------------------------------------------------------------------------
2. FUNCTIONAL UNIT/RESOURCE MAPPING
-------------------------------------------------------------------------------
AdderBeforeBoundsCheck:
  Outputs: AddrSz + 1 bits (non-wrapping sum; low AddrSz bits used as wrapped address,
           full AddrSz + 1 bits used by CSetBounds)
  - ADD      : Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetBounds, Load, Store
  - ClearLsb : Cjalr
  base: pcc.addr (Branch, Cjal, AuiPcc),
        cs1.addr (Cjalr, AuiCgp, CIncAddr, CSetBounds, Load, Store)
  offset: bimm12 (Branch), jimm20 (Cjal), uimm20_11 (AuiPcc, AuiCgp),
        cs2.addr (CIncAddr & !isImm, CSetBounds & !isImm),
        zimm12 (CSetBounds & isImm),
        store_imm (Store),
        simm12 (Cjalr, Load, CIncAddr & isImm)

AdderAccessEnd:
  Outputs: exclusive end address (AddrSz + 2 bits wide, so it never wraps)
  addr: AdderBeforeBoundsCheck (Load, Store)
  lgSize: memSize (Load, Store)

AdderToOutput:
  - ADD : Cjal, Cjalr, AddSub (when ADD/ADDI)
  - SUB : AddSub (when SUB/CSub), CGetLen
  base: pcc.addr (Cjal, Cjalr), cs1.top (CGetLen), cs1.addr (AddSub)
  offset: 2 (Cjal, Cjalr) IF Compressed, 4 (Cjal, Cjalr) IF !Compressed,
        cs2.addr (AddSub & !isImm), simm12 (AddSub & isImm), cs1.base (CGetLen)

ComparatorGeneral:
  Outputs: cond, eq
  - EQ         : Branch (when BEQ/BNE), CSetEqual
  - LTSigned   : Branch (when BLT/BGE), Slt (when SLT/SLTI)
  - LTUnsigned : Branch (when BLTU/BGEU), Slt (when SLTU/SLTIU)
  - Invert     : Branch (when BNE/BGE/BGEU)
  op1: cs1.addr (Branch, Slt, CSetEqual)
  op2: cs2.addr (Branch, Slt & !isImm, CSetEqual), simm12 (Slt & isImm)

CjalrUnit:
  Outputs: tag, ecap, interruptStatus
  - CheckSentryAndUnseal : Cjalr
  inBounds: AddrBoundsCheck (Cjalr)
  cs1: cs1 (Cjalr)
  inst: inst (Cjalr)

Logical:
  - AND : Logical (when AND/ANDI)
  - OR  : Logical (when OR/ORI)
  - XOR : Logical (when XOR/XORI)
  inst: inst (Logical)
  op1: cs1.addr (Logical)
  op2: cs2.addr (Logical & !isImm), simm12 (Logical & isImm)

CAndPerm:
  Outputs: tag, ecap
  - MaskPerms : CAndPerm
  tag: cs1.tag (CAndPerm)
  ecap: cs1.ecap (CAndPerm)
  cs2Addr: cs2.addr (CAndPerm)

SealerUnsealer:
  Outputs: tag, ecap
  - Seal   : Seal
  - Unseal : Unseal
  tag: cs1.tag (Seal, Unseal)
  ecap: cs1.ecap (Seal, Unseal)
  cs2: cs2 (Seal, Unseal)
  inBounds: AddrBoundsCheck (Seal, Unseal)

Bounds:
  Outputs: m, cE, base, top, cram, length, exact
  - SetBounds   : CSetBounds
  - ComputeCram : Cram
  - ComputeCrrl : Crrl
  - RoundDown   : CSetBounds (when CSetBoundsRoundDown)
  base: cs1.addr (CSetBounds, Cram, Crrl)
  length: cs2.addr (CSetBounds & !isImm), cs1.addr (Cram, Crrl), zimm12 (CSetBounds & isImm)

BoundsTag:
  - CalcBoundsExactTag : CSetBounds (when CSetBoundsExact)
  inBounds: AddrBoundsCheck (CSetBounds)
  boundsAreExact: Bounds.exact (CSetBounds)

Saturater (Mux):
  - CGetBase : CGetBase
  - CGetTop  : CGetTop
  - CGetLen  : CGetLen
  base: cs1.base (CGetBase, CGetLen)
  top: cs1.top (CGetTop, CGetLen)
  sub: AdderToOutput (CGetLen)

Shifter:
  - ShiftLeftLogical     : Shift (when SLL/SLLI)
  - ShiftRightLogical    : Shift (when SRL/SRLI)
  - ShiftRightArithmetic : Shift (when SRA/SRAI)
  inst: inst (Shift)
  data: cs1.addr (Shift)
  shamt: cs2.addr (Shift & !isImm), shamt (Shift & isImm)

AdderBeforeRepCheck:
  - ADD : Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetAddr
  base: pcc.base (Branch, Cjal, AuiPcc), cs1.base (Cjalr, AuiCgp, CIncAddr, CSetAddr)
  exp: pcc.exp (Branch, Cjal, AuiPcc), cs1.exp (Cjalr, AuiCgp, CIncAddr, CSetAddr)

ComparatorTopOrRep:
  Outputs: lt, eq
  - LTEUnsigned : CTestSubset, CSetBounds, Load, Store
  - LTUnsigned  : Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetAddr, Seal, Unseal
  addr: AdderBeforeBoundsCheck[31:0] (Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr),
        AdderBeforeBoundsCheck[32:0] (CSetBounds),
        AdderAccessEnd (Load, Store),
        cs2.addr (Seal, CSetAddr), cs1.otype (Unseal), cs2.top (CTestSubset)
  topRep: AdderBeforeRepCheck (Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetAddr),
        cs2.top (Seal, Unseal), cs1.top (CTestSubset, CSetBounds, Load, Store)

ComparatorBase:
  - GTEUnsigned : Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetAddr, CSetBounds, Seal, Unseal, Load, Store,
                  CTestSubset
  addr: AdderBeforeBoundsCheck (Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, Load, Store),
        cs2.addr (Seal, CSetAddr), cs1.otype (Unseal), cs2.base (CTestSubset), cs1.addr (CSetBounds)
  base: pcc.base (Branch, Cjal, AuiPcc),
        cs2.base (Seal, Unseal),
        cs1.base (Cjalr, AuiCgp, CIncAddr, CSetAddr, CTestSubset, CSetBounds, Load, Store)

AddrBoundsCheck:
  - CheckInBoundsAndUnsealed : Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetAddr, CSetBounds, Load, Store, Seal, Unseal
  tag: pcc.tag (Branch, Cjal, AuiPcc),
        cs1.tag (Cjalr, AuiCgp, CIncAddr, CSetAddr, CSetBounds, Load, Store, Seal, Unseal)
  topLt: ComparatorTopOrRep.lt
        (Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetAddr, CSetBounds, Load, Store, Seal, Unseal)
  baseGe: ComparatorBase
        (Branch, Cjal, Cjalr, AuiPcc, AuiCgp, CIncAddr, CSetAddr, CSetBounds, Load, Store, Seal, Unseal)
  ecap: pcc.ecap (Branch, Cjal, AuiPcc),
        cs2.ecap (Seal, Unseal),
        cs1.ecap (Cjalr, AuiCgp, CIncAddr, CSetAddr, CSetBounds, Load, Store)

CapSubset:
  - Subset : CTestSubset
  topLe: ComparatorTopOrRep.lt (CTestSubset), ComparatorTopOrRep.eq (CTestSubset)
  baseGe: ComparatorBase (CTestSubset)
  perms1: cs1.perms (CTestSubset)
  perms2: cs2.perms (CTestSubset)
  tag1: cs1.tag (CTestSubset)
  tag2: cs2.tag (CTestSubset)

CapEq:
  - Eq : CSetEqual
  addrEq: ComparatorGeneral.eq (CSetEqual)
  tag1: cs1.tag (CSetEqual)
  tag2: cs2.tag (CSetEqual)
  ecap1: cs1.ecap (CSetEqual)
  ecap2: cs2.ecap (CSetEqual)

ScrSanitizer:
  - SanitizeTag : Scr
  tag: cs1.tag (Scr)
  addr: cs1.addr (Scr)
  inst: inst (Scr)

EncodeCap:
  Outputs: cap
  - Compress : CGetHigh, Store
  ecap: cs2.ecap (Store), cs1.ecap (CGetHigh)

DecodeCap:
  Outputs: ecap
  - Decompress : CSetHigh
  cap: cs2.addr (CSetHigh)
  addr: cs1.addr (CSetHigh)

Exception (Mux):
  Outputs: isException, mcause, isScr, regIdx, mtval
  - ECall  : ECall
  - EBreak : EBreak
  - Load   : Load
  - Store  : Store
  fetchExc: fetchExc (all)
  decodeExc: decodeExc (all)
  inst: inst (all)
  cs1Tag: cs1.tag (Load, Store)
  cs1ECap: cs1.ecap (Load, Store)
  inBounds: AddrBoundsCheck (Load, Store)
  addr: AdderBeforeBoundsCheck (Load, Store)

NonMemException:
  Outputs: isNonMemException
  - ECall  : ECall
  - EBreak : EBreak
  fetchExc: fetchExc (all)
  decodeExc: decodeExc (all)

DataMem (Mux):
  Outputs: isDataMem, (Mem {memSize, LoadOp {isUnsigned, isLM, isLG, isMC} OR Store {tag, cap, addr}} OR
                       Fence {RR, RW, WR, WW, FenceI})
  - Load  : Load
  - Store : Store
  - Fence : Fence
  cs1Perms: cs1.perms (Load, Store)
  cs2Perms: cs2.perms (Store)
  inst: inst (Load, Store, Fence)
  storeTag: cs2.tag (Store)
  storeCap: EncodeCap (Store)
  cs2Addr: cs2.addr (Store)

MulDiv:
  Outputs: isMulDiv, (Mul {op2, isHigh, op1Signed, op2Signed} OR
                      Div {op2, isUnsigned, isRem})
  - MulDiv : MulDiv
  inst: inst (MulDiv)
  cs2Addr: cs2.addr (MulDiv)

ControlFlow (Mux):
  Outputs: isCf, CfPayload {NewPcc, capChanged, CfOp {ControlFlowAddrOnly {Branch {isTaken} OR Cjal} OR
                                                      ControlFlowAddrECap {interruptStatus, op {Cjalr {isCall, isReturn} OR Mret {isMiRet}}}}}
  - Mret   : Mret
  - Cjal   : Cjal
  - Cjalr  : Cjalr
  - Branch : Branch
  isCond: ComparatorGeneral.cond (Branch)
  addrIn: AdderBeforeBoundsCheck (Branch, Cjal, Cjalr)
  inBounds: AddrBoundsCheck (Branch, Cjal)
  cjalrTag: CjalrUnit.tag (Cjalr)
  cjalrEcap: CjalrUnit.ecap (Cjalr)
  cjalrIntStatus: CjalrUnit.interruptStatus (Cjalr)
  pccTag: pcc.tag (Branch, Cjal, Cjalr)
  pccEcap: pcc.ecap (Cjalr)
  inst: inst (Cjal, Cjalr)

ScrCsr (Mux):
  Outputs: isScrCsr, SpecialDest, SpecialValue, isSet, isClear, isWrite
  - Scr   : Scr
  - Csr   : Csr
  scrIdx: readWriteScrIdx (Scr)
  csrIdx: readWriteCsrIdx (Csr)
  newTag: ScrSanitizer (Scr)
  cs1Ecap: cs1.ecap (Scr)
  operand: zimm5 (Csr & isImm), cs1.addr (Csr & !isImm, Scr)
  inst: inst (Scr, Csr)

Exception
DataMem
MulDiv
ControlFlow
ScrCsr
NonMemException

Reg.tag: pcc.tag (Cjal),
         cs1.tag (Cjalr, CMove),
         AddrBoundsCheck (AuiPcc, AuiCgp, CIncAddr, CSetAddr),
         BoundsTag (CSetBounds),
         CAndPerm.tag (CAndPerm),
         SealerUnsealer.tag (Seal, Unseal),
         0 (Lui, AddSub, Slt, Shift, Logical, CGetPerm, CGetType, CGetBase, CGetTag, CGetAddr, CGetHigh,
            CGetTop, CGetLen, Cram, Crrl, CSetEqual, CTestSubset, CSetHigh, CClearTag)

Reg.ecap: pcc.ecap (AuiPcc, Cjal, Cjalr),
          cs1.ecap (AuiCgp, CIncAddr, CSetAddr, CClearTag, CMove),
          DecodeCap (CSetHigh),
          CAndPerm.ecap (CAndPerm),
          SealerUnsealer.ecap (Seal, Unseal),
          {cs1.R, cs1.perms, cs1.otype, Bounds.cE, Bounds.top, Bounds.base} (CSetBounds),
          0 (Lui, AddSub, Slt, Shift, Logical, CGetPerm, CGetType, CGetBase, CGetTag, CGetAddr, CGetHigh,
             CGetTop, CGetLen, Cram, Crrl, CSetEqual, CTestSubset)

Reg.addr: AdderBeforeBoundsCheck (AuiPcc, AuiCgp, CIncAddr, Load, Store),
          ComparatorGeneral.cond (Slt), Shifter (Shift), Logical (Logical),
          AdderToOutput (Cjal, Cjalr, AddSub),
          cs1.perms (CGetPerm), cs1.otype (CGetType), cs1.tag (CGetTag),
          EncodeCap (CGetHigh),
          Saturater (CGetBase, CGetLen, CGetTop),
          cs2.addr (CSetAddr),
          cs1.addr (CGetAddr, CAndPerm, CClearTag, Seal, Unseal, CMove, CSetHigh, CSetBounds, MulDiv),
          Bounds.cram (Cram), Bounds.length (Crrl),
          CapSubset (CTestSubset), CapEq (CSetEqual),
          uimm20 (Lui)
*)

From Stdlib Require Import String List ZArith Zmod.
From Guru Require Import Primitives Library Syntax Combinators Notations MergeFold.
From Cheriot Require Import SpecDefines.

Set Implicit Arguments.
Unset Strict Implicit.
Set Asymmetric Patterns.

Import ListNotations.
Local Open Scope guru_scope.
Local Open Scope string_scope.

Section DecodeInstGroup.
  Variable ty : Kind -> Type.
  Variable group : ty InstGroup.

  Definition decodeInstGroup : LetExpr ty AluControl :=
    RetE (STRUCT {
      (* "AdderBeforeBoundsCheck_clearLsb" ::= ##group`"Cjalr" ; *)
      (* "AdderBeforeBoundsCheck_base_isPccAddrNotCs1Addr" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"AuiPcc" ] ; *)
      (* "AdderBeforeBoundsCheck_offset_bimm12" ::= ##group`"Branch" ; *)
      (* "AdderBeforeBoundsCheck_offset_jimm20" ::= ##group`"Cjal" ; *)
      "AdderBeforeBoundsCheck_offset_uimm20_11" ::= Or [ ##group`"AuiPcc"; ##group`"AuiCgp" ] ;
      "AdderBeforeBoundsCheck_offset_cs2Addr" ::=
        Or [ And [ ##group`"CIncAddr"; Not ##group`"isImm" ];
             And [ ##group`"CSetBounds"; Not ##group`"isImm" ] ] ;
      "AdderBeforeBoundsCheck_offset_zimm12" ::=
        And [ ##group`"CSetBounds"; ##group`"isImm" ] ;
      (* "AdderBeforeBoundsCheck_offset_store_imm" ::= ##group`"Store" ; *)
      (* "AdderBeforeBoundsCheck_offset_simm12" ::=
        Or [ ##group`"Cjalr"; ##group`"Load";
             And [ ##group`"CIncAddr"; ##group`"isImm" ] ] ; *)

      "AdderToOutput_isSub" ::= Or [ And [ ##group`"AddSub"; ##group`"AddSub_isSub" ]; ##group`"CGetLen" ] ;
      "AdderToOutput_base_pccAddr" ::= Or [ ##group`"Cjal"; ##group`"Cjalr" ] ;
      (* "AdderToOutput_base_cs1Top" ::= ##group`"CGetLen" ; *)
      (* "AdderToOutput_base_cs1Addr" ::= ##group`"AddSub" ; *)
      "AdderToOutput_offset_const2" ::=
        And [ ##group`"isCompressed";
              Or [ ##group`"Cjal"; ##group`"Cjalr" ] ] ;
      (* "AdderToOutput_offset_const4" ::=
        And [ Not ##group`"isCompressed";
              Or [ ##group`"Cjal"; ##group`"Cjalr" ] ] ; *)
      "AdderToOutput_offset_cs2Addr" ::= And [ ##group`"AddSub"; Not ##group`"isImm" ] ;
      "AdderToOutput_offset_simm12" ::= And [ ##group`"AddSub"; ##group`"isImm" ] ;
      (* "AdderToOutput_offset_cs1Base" ::= ##group`"CGetLen" ; *)

      "ComparatorGeneral_isUnsigned" ::= ##group`"ComparatorGeneral_isUnsigned" ;
      "ComparatorGeneral_checkLt" ::= ##group`"ComparatorGeneral_checkLt" ;
      "ComparatorGeneral_checkEq" ::= ##group`"ComparatorGeneral_checkEq" ;
      "ComparatorGeneral_invertRes" ::= ##group`"ComparatorGeneral_invertRes" ;
      "ComparatorGeneral_op2_isCs2AddrNotSimm12" ::=
        Or [ ##group`"Branch"; ##group`"CSetEqual";
              And [ ##group`"Slt"; Not ##group`"isImm" ] ] ;

      "Logical_op2_isCs2AddrNotSimm12" ::= And [ ##group`"Logical"; Not ##group`"isImm" ] ;

      (* "SealerUnsealer_isUnseal" ::= ##group`"Unseal" ; *)

      "Bounds_isRoundDown" ::= ##group`"CSetBounds_isRoundDown" ;
      "Bounds_length_cs2Addr" ::= And [ ##group`"CSetBounds"; Not ##group`"isImm" ] ;
      "Bounds_length_cs1Addr" ::= Or [ ##group`"Cram"; ##group`"Crrl" ] ;
      (* "Bounds_length_zimm12" ::= And [ ##group`"CSetBounds"; ##group`"isImm" ] ; *)

      "BoundsTag_instIsExact" ::= ##group`"CSetBounds_isExact" ;

      "Saturater_isBase" ::= ##group`"CGetBase" ;
      "Saturater_isTop" ::= ##group`"CGetTop" ;
      (* "Saturater_isLen" ::= ##group`"CGetLen" ; *)

      "Shifter_shamt_isCs2AddrNotShamt" ::= And [ ##group`"Shift"; Not ##group`"isImm" ] ;

      (* "AdderBeforeRepCheck_base_isPccBaseNotCs1Base" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"AuiPcc" ] ; *)
      (* "AdderBeforeRepCheck_exp_isPccExpNotCs1Exp" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"AuiPcc" ] ; *)

      "ComparatorTopOrRep_checkLte" ::=
        Or [ ##group`"CTestSubset"; ##group`"CSetBounds"; ##group`"Load"; ##group`"Store" ] ;
      "ComparatorTopOrRep_addr_AdderBeforeBoundsCheck" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
              ##group`"CIncAddr" ] ;
      (* "ComparatorTopOrRep_addr_AdderBeforeBoundsCheckFull" ::= ##group`"CSetBounds" ; *)
      "ComparatorTopOrRep_addr_AdderAccessEnd" ::= Or [ ##group`"Load"; ##group`"Store" ] ;
      (* "ComparatorTopOrRep_addr_cs2Addr" ::= Or [ ##group`"Seal"; ##group`"CSetAddr" ] ; *)
      (* "ComparatorTopOrRep_addr_cs1OType" ::= ##group`"Unseal" ; *)
      (* "ComparatorTopOrRep_addr_cs2Top" ::= ##group`"CTestSubset" ; *)
      "ComparatorTopOrRep_topRep_AdderBeforeRepCheck" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
              ##group`"CIncAddr"; ##group`"CSetAddr" ] ;
      (* "ComparatorTopOrRep_topRep_cs2Top" ::=
        Or [ ##group`"Seal"; ##group`"Unseal" ] ; *)
      (* "ComparatorTopOrRep_topRep_cs1Top" ::=
        Or [ ##group`"CTestSubset"; ##group`"CSetBounds"; ##group`"Load"; ##group`"Store" ] ; *)

      "ComparatorBase_addr_AdderBeforeBoundsCheck" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
              ##group`"CIncAddr"; ##group`"Load"; ##group`"Store" ] ;
      (* "ComparatorBase_addr_cs2Addr" ::= Or [ ##group`"Seal"; ##group`"CSetAddr" ] ; *)
      (* "ComparatorBase_addr_cs1OType" ::= ##group`"Unseal" ; *)
      (* "ComparatorBase_addr_cs2Base" ::= ##group`"CTestSubset" ; *)
      (* "ComparatorBase_addr_cs1Addr" ::= ##group`"CSetBounds" ; *)
      (* "ComparatorBase_base_pccBase" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"AuiPcc" ] ; *)
      (* "ComparatorBase_base_cs2Base" ::=
        Or [ ##group`"Seal"; ##group`"Unseal" ] ; *)
      (* "ComparatorBase_base_cs1Base" ::=
        Or [ ##group`"Cjalr"; ##group`"AuiCgp"; ##group`"CIncAddr"; ##group`"CSetAddr";
              ##group`"CTestSubset"; ##group`"CSetBounds"; ##group`"Load"; ##group`"Store" ] ; *)

      (* "AddrBoundsCheck_tag_isPccTagNotCs1Tag" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"AuiPcc" ] ; *)
      (* "AddrBoundsCheck_ecap_pccECap" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"AuiPcc" ] ; *)
      (* "AddrBoundsCheck_ecap_cs2ECap" ::=
        Or [ ##group`"Seal"; ##group`"Unseal" ] ; *)
      (* "AddrBoundsCheck_ecap_cs1ECap" ::=
        Or [ ##group`"Cjalr"; ##group`"AuiCgp"; ##group`"CIncAddr"; ##group`"CSetAddr";
              ##group`"CSetBounds"; ##group`"Load"; ##group`"Store" ] ; *)

      (* "EncodeCap_ecap_isCs2EcapNotCs1Ecap" ::= ##group`"Store" ; *)

      (* "Exception_isECall" ::= ##group`"ECall" ; *)
      (* "Exception_isEBreak" ::= ##group`"EBreak" ; *)
      (* "Exception_isLoad" ::= ##group`"Load" ; *)
      (* "Exception_isStore" ::= ##group`"Store" ; *)

      (* "NonMemException_isECall" ::= ##group`"ECall" ; *)
      (* "NonMemException_isEBreak" ::= ##group`"EBreak" ; *)

      (* "DataMem_isLoad" ::= ##group`"Load" ; *)
      (* "DataMem_isStore" ::= ##group`"Store" ; *)
      "DataMem_isFence" ::= ##group`"Fence" ;

      "MulDiv_isMulDiv" ::= ##group`"MulDiv" ;

      "ControlFlow_isMret" ::= ##group`"Mret" ;
      (* "ControlFlow_isCjal" ::= ##group`"Cjal" ; *)
      (* "ControlFlow_isCjalr" ::= ##group`"Cjalr" ; *)
      (* "ControlFlow_isBranch" ::= ##group`"Branch" ; *)

      "ScrCsr_isScr" ::= ##group`"Scr" ;
      "ScrCsr_isCsr" ::= ##group`"Csr" ;
      "ScrCsr_operand_isZimm5NotCs1Addr" ::= And [ ##group`"Csr"; ##group`"isImm" ] ;

      (* "Reg_tag_pccTag" ::= ##group`"Cjal" ; *)
      "Reg_tag_cs1Tag" ::= Or [ ##group`"Cjalr"; ##group`"CMove" ] ;
      "Reg_tag_AddrBoundsCheck" ::=
        Or [ ##group`"AuiPcc"; ##group`"AuiCgp"; ##group`"CIncAddr"; ##group`"CSetAddr" ] ;
      (* "Reg_tag_BoundsTag" ::= ##group`"CSetBounds" ; *)
      (* "Reg_tag_CAndPerm" ::= ##group`"CAndPerm" ; *)
      (* "Reg_tag_SealerUnsealer" ::= Or [ ##group`"Seal"; ##group`"Unseal" ] ; *)
      (* "Reg_tag_zero" ::=
        Or [ ##group`"Lui"; ##group`"AddSub"; ##group`"Slt"; ##group`"Shift";
              ##group`"Logical"; ##group`"CGetPerm"; ##group`"CGetType"; ##group`"CGetBase";
              ##group`"CGetTag"; ##group`"CGetAddr"; ##group`"CGetHigh"; ##group`"CGetTop";
              ##group`"CSetHigh"; ##group`"CClearTag"; ##group`"CGetLen"; ##group`"Cram";
              ##group`"Crrl"; ##group`"CTestSubset"; ##group`"CSetEqual" ] ; *)

      "Reg_ecap_pccEcap" ::= Or [ ##group`"AuiPcc"; ##group`"Cjal"; ##group`"Cjalr" ] ;
      "Reg_ecap_cs1Ecap" ::=
        Or [ ##group`"AuiCgp"; ##group`"CIncAddr"; ##group`"CSetAddr"; ##group`"CClearTag";
              ##group`"CMove" ] ;
      "Reg_ecap_decodedECap" ::= ##group`"CSetHigh" ;
      (* "Reg_ecap_CAndPerm" ::= ##group`"CAndPerm" ; *)
      (* "Reg_ecap_SealerUnsealer" ::= Or [ ##group`"Seal"; ##group`"Unseal" ] ; *)
      (* "Reg_ecap_Bounds" ::= ##group`"CSetBounds" ; *)
      (* "Reg_ecap_zero" ::=
        Or [ ##group`"Lui"; ##group`"AddSub"; ##group`"Slt"; ##group`"Shift";
              ##group`"Logical"; ##group`"CGetPerm"; ##group`"CGetType"; ##group`"CGetBase";
              ##group`"CGetTag"; ##group`"CGetAddr"; ##group`"CGetHigh"; ##group`"CGetTop";
              ##group`"CGetLen"; ##group`"Cram"; ##group`"Crrl"; ##group`"CTestSubset";
              ##group`"CSetEqual" ] ; *)

      "Reg_addr_AdderBeforeBoundsCheck" ::=
        Or [ ##group`"AuiPcc"; ##group`"AuiCgp"; ##group`"CIncAddr"; ##group`"Load"; ##group`"Store" ] ;
      "Reg_addr_ComparatorGeneralLt" ::= ##group`"Slt" ;
      "Reg_addr_Shifter" ::= ##group`"Shift" ;
      "Reg_addr_Logical" ::= ##group`"Logical" ;
      "Reg_addr_AdderToOutput" ::=
        Or [ ##group`"Cjal"; ##group`"Cjalr"; ##group`"AddSub" ] ;
      "Reg_addr_CGetPerm" ::= ##group`"CGetPerm" ;
      "Reg_addr_CGetType" ::= ##group`"CGetType" ;
      "Reg_addr_CGetTag" ::= ##group`"CGetTag" ;
      "Reg_addr_CGetHigh" ::= ##group`"CGetHigh" ;
      "Reg_addr_Saturater" ::=
        Or [ ##group`"CGetBase"; ##group`"CGetLen"; ##group`"CGetTop" ] ;
      "Reg_addr_cs2Addr" ::= ##group`"CSetAddr" ;
      "Reg_addr_cs1Addr" ::=
        Or [ ##group`"CGetAddr"; ##group`"CAndPerm"; ##group`"CClearTag";
              ##group`"Seal"; ##group`"Unseal"; ##group`"CMove";
              ##group`"CSetHigh"; ##group`"CSetBounds"; ##group`"MulDiv" ] ;
      "Reg_addr_BoundsCram" ::= ##group`"Cram" ;
      "Reg_addr_BoundsCrrl" ::= ##group`"Crrl" ;
      (* "Reg_addr_CapSubset" ::= ##group`"CTestSubset" ; *)
      "Reg_addr_CapEq" ::= ##group`"CSetEqual" ;
      (* "Reg_addr_uimm20" ::= ##group`"Lui" ; *)

      "Branch" ::= ##group`"Branch" ;
      "Cjal" ::= ##group`"Cjal" ;
      "Cjalr" ::= ##group`"Cjalr" ;
      "Load" ::= ##group`"Load" ;
      "Store" ::= ##group`"Store" ;
      "ECall" ::= ##group`"ECall" ;
      "EBreak" ::= ##group`"EBreak" ;
      "Unseal" ::= ##group`"Unseal" ;
      "CSetBounds" ::= ##group`"CSetBounds" ;
      "CGetLen" ::= ##group`"CGetLen" ;
      "CTestSubset" ::= ##group`"CTestSubset" ;
      "CAndPerm" ::= ##group`"CAndPerm" ;
      "BranchOrCjalOrAuiPcc" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"AuiPcc" ] ;
      "SealOrSetAddr" ::= Or [ ##group`"Seal"; ##group`"CSetAddr" ] ;
      "SealOrUnseal" ::= Or [ ##group`"Seal"; ##group`"Unseal" ]
    }).
End DecodeInstGroup.

Section ConstructAluIn.
  Variable ty : Kind -> Type.
  Variable aluInGroup : ty AluInInstGroup.

  Definition constructAluIn : LetExpr ty AluIn :=
    LetE group : InstGroup  <- ##aluInGroup`"instGroup" ;
    LETE ctrl  : AluControl <- decodeInstGroup group ;
    @RetE _ AluIn (STRUCT {
      "readWriteScrIdx"     ::= ##aluInGroup`"readWriteScrIdx" ;
      "readWriteCsrIdx"     ::= ##aluInGroup`"readWriteCsrIdx" ;
      "writesCd"            ::= ##aluInGroup`"writesCd" ;
      "inst"                ::= ##aluInGroup`"inst" ;
      "decodeExc"           ::= ##aluInGroup`"decodeExc" ;
      "fetchExc"            ::= ##aluInGroup`"fetchExc" ;
      "cs1"                 ::= ##aluInGroup`"cs1" ;
      "cs2"                 ::= ##aluInGroup`"cs2" ;
      "aluControl"          ::= #ctrl
    }).
End ConstructAluIn.

Section GetFunctionalUnits.
  Variable ty : Kind -> Type.
  Variable group : ty InstGroup.

  Definition getFunctionalUnitsForInstGroup : LetExpr ty FunctionalUnits :=
    RetE (STRUCT {
      "AdderBeforeBoundsCheck" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
             ##group`"CIncAddr"; ##group`"CSetBounds";
             ##group`"Load"; ##group`"Store" ] ;
      "AdderAccessEnd" ::= Or [ ##group`"Load"; ##group`"Store" ] ;
      "AdderToOutput" ::= Or [ ##group`"Cjal"; ##group`"Cjalr"; ##group`"AddSub"; ##group`"CGetLen" ] ;
      "ComparatorGeneral" ::= Or [ ##group`"Branch"; ##group`"Slt"; ##group`"CSetEqual" ] ;
      "CjalrUnit" ::= ##group`"Cjalr" ;
      "Logical" ::= ##group`"Logical" ;
      "CAndPerm" ::= ##group`"CAndPerm" ;
      "SealerUnsealer" ::= Or [ ##group`"Seal"; ##group`"Unseal" ] ;
      "Bounds" ::= Or [ ##group`"CSetBounds"; ##group`"Cram"; ##group`"Crrl" ] ;
      "BoundsTag" ::= ##group`"CSetBounds" ;
      "Saturater" ::= Or [ ##group`"CGetBase"; ##group`"CGetLen"; ##group`"CGetTop" ] ;
      "Shifter" ::= ##group`"Shift" ;
      "AdderBeforeRepCheck" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
             ##group`"CIncAddr"; ##group`"CSetAddr" ] ;
      "ComparatorTopOrRep" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
             ##group`"CIncAddr"; ##group`"CSetAddr"; ##group`"CTestSubset";
             ##group`"CSetBounds"; ##group`"Seal"; ##group`"Unseal";
             ##group`"Load"; ##group`"Store" ] ;
      "ComparatorBase" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
             ##group`"CIncAddr"; ##group`"CSetAddr"; ##group`"CTestSubset";
             ##group`"CSetBounds"; ##group`"Seal"; ##group`"Unseal";
             ##group`"Load"; ##group`"Store" ] ;
      "AddrBoundsCheck" ::=
        Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"AuiPcc"; ##group`"AuiCgp";
             ##group`"CIncAddr"; ##group`"CSetAddr"; ##group`"CSetBounds";
             ##group`"Seal"; ##group`"Unseal"; ##group`"Load"; ##group`"Store" ] ;
      "CapSubset" ::= ##group`"CTestSubset" ;
      "CapEq" ::= ##group`"CSetEqual" ;
      "ScrSanitizer" ::= ##group`"Scr" ;
      "EncodeCap" ::= Or [ ##group`"CGetHigh"; ##group`"Store" ] ;
      "DecodeCap" ::= ##group`"CSetHigh" ;
      "Exception" ::= Or [ ##group`"Load"; ##group`"Store"; ##group`"ECall"; ##group`"EBreak" ] ;
      "NonMemException" ::= Or [ ##group`"ECall"; ##group`"EBreak" ] ;
      "DataMem" ::= Or [ ##group`"Load"; ##group`"Store"; ##group`"Fence" ] ;
      "MulDiv" ::= ##group`"MulDiv" ;
      "ControlFlow" ::= Or [ ##group`"Branch"; ##group`"Cjal"; ##group`"Cjalr"; ##group`"Mret" ] ;
      "ScrCsr" ::= Or [ ##group`"Scr"; ##group`"Csr" ]
    }).
End GetFunctionalUnits.

Section FunctionalUnits.
  Variable ty : Kind -> Type.

  Definition AdderBeforeBoundsCheck (clearLsb : ty Bool) (base offset : ty Addr) : LetExpr ty (Bit (AddrSz + 1)) :=
    LetE sum : Bit (AddrSz + 1) <- Add [ ZeroExtend 1 #base; ZeroExtend 1 #offset ];
    LetE lsb : Bit 1 <- ITE #clearLsb (Const ty (Bit 1) Zmod.zero) (TruncLsb AddrSz 1 #sum);
    RetE {< TruncMsb AddrSz 1 #sum, #lsb >}.

  (* Exclusive end of an access of 2^lgSize bytes starting at addr; it is computed with two extra
     bits so that it never wraps around *)
  Definition AdderAccessEnd (addr : ty Addr) (lgSize : ty (Bit LgLgNumBytesFullCapSz))
  : LetExpr ty (Bit (AddrSz + 2)) :=
    LetE size : Bit (AddrSz + 2) <- Sll $1 #lgSize ;
    LetE accessEnd : Bit (AddrSz + 2) <- Add [ ZeroExtendTo (AddrSz + 2) #addr; #size ] ;
    RetE #accessEnd.

  Definition AdderToOutput (isSub : ty Bool) (base offset : ty (Bit Xlen)) : LetExpr ty (Bit Xlen) :=
    LetE op2 : Bit Xlen <- ITE #isSub (Not #offset) #offset;
    LetE cin : Bit Xlen <- ZeroExtendTo Xlen (ToBit #isSub);
    LetE sum : Bit Xlen <- Add [ #base; #op2; #cin ];
    RetE #sum.

  Definition ComparatorGeneralRes := STRUCT_TYPE {
    "cond" :: Bool ;
    "eq"   :: Bool }.

  Definition ComparatorGeneral (isUnsigned checkLt checkEq invertRes : ty Bool) (op1 op2 : ty (Bit Xlen))
  : LetExpr ty ComparatorGeneralRes :=
    LetE flipBit : Bit 1 <- ToBit (Not #isUnsigned) ;
    let flipMsb e:= {< Xor [#flipBit; TruncMsb 1 (Xlen-1) e], TruncLsb 1 (Xlen-1) e >} in
    LetE op1_flipped : Bit Xlen <- flipMsb #op1 ;
    LetE op2_flipped : Bit Xlen <- flipMsb #op2 ;
    LetE ltRes : Bool <- Ult #op1_flipped #op2_flipped;
    LetE eqRes : Bool <- Eq #op1 #op2;
    LetE cond  : Bool <- Or [ And [ #checkLt; #ltRes ]; And [ #checkEq; #eqRes ] ];
    LetE finalRes : Bool <- ITE #invertRes (Not #cond) #cond;
    @RetE _ ComparatorGeneralRes (STRUCT { "cond" ::= #finalRes; "eq" ::= #eqRes }).

  Definition CjalrUnitRes := STRUCT_TYPE {
    "tag"             :: Bool;
    "ecap"            :: ECap;
    "interruptStatus" :: Option Bool }.

  Definition CjalrUnit (inBounds : ty Bool) (cs1 : ty FullECapWithTag) (inst : ty Inst)
  : LetExpr ty CjalrUnitRes :=
    LetE cs1Tag : Bool <- ##cs1`"tag" ;
    LetE cs1ECap : ECap <- ##cs1`"ecap" ;
    LetE cs1PermEx : Bool <- ##cs1ECap`"perms"`"EX" ;
    LetE cs1Sealed : Bool <- isSealed cs1ECap ;
    LetE notCs1Sealed : Bool <- Not #cs1Sealed ;

    LetE cdNum : Bit RegIdxSz <- getCd inst ;
    LetE cs1Num : Bit RegIdxSz <- getCs1 inst ;
    LetE immZero : Bool <- isZero (#inst`[31:20]) ;
    LetE lsbZero : Bool <- isZero (TruncLsb (AddrSz - 1) 1 (##cs1`"addr")) ;

    LetE isCdZero : Bool <- isZero #cdNum ;
    LetE isCs1Cra : Bool <- Eq #cs1Num $Cra ;
    LetE isCdCra  : Bool <- Eq #cdNum $Cra ;
    LetE isReturn : Bool <- And [#isCdZero; #isCs1Cra] ;
    LetE isCall   : Bool <- #isCdCra ;

    LetE cs1OType : Bit CapOTypeSz <- getFullOType cs1ECap ;

    LetE nextPccLegal : Bool <- caseDefault [ (#isReturn, isRetSentry cs1OType);
                                              (#isCall, Or [#notCs1Sealed; isCallSentry cs1OType]) ]
                                  (Or [#notCs1Sealed; isSentryIh cs1OType]);

    LetE addrOk : Bool <- ITE #cs1Sealed (And [ #immZero; #lsbZero ]) #inBounds ;
    LetE nextPccTag : Bool <-
      And [ #cs1Tag; #cs1PermEx; #nextPccLegal; #addrOk ] ;
    LetE nextPccECap : ECap <- ##cs1ECap `{ "cOType" <- Const ty (Bit CapcOTypeSz) Zmod.zero } ;

    LetE nextIntStatus : Option Bool <-
      STRUCT { "data"  ::= isSentryIe cs1OType ;
               "valid" ::= And [#nextPccTag; #cs1Sealed; Not (isSentryIh cs1OType)] } ;

    @RetE _ CjalrUnitRes (STRUCT { "tag"             ::= #nextPccTag;
                                   "ecap"            ::= #nextPccECap;
                                   "interruptStatus" ::= #nextIntStatus }).

  Definition Logical (inst : ty Inst) (op1 op2 : ty (Bit Xlen)) : LetExpr ty (Bit Xlen) :=
    LetE opSel  : Bit 2 <- #inst`[13:12] ;
    LetE andRes : Bit Xlen <- And [ #op1; #op2 ];
    LetE orRes  : Bit Xlen <- Or [ #op1; #op2 ];
    LetE xorRes : Bit Xlen <- Xor [ #op1; #op2 ];
    LetE selArr : Array 2 Bool <- FromBit (Array 2 Bool) #opSel;
    RetE (ITE (#selArr$[1]) (ITE (#selArr$[0]) #andRes #orRes) #xorRes).

  Definition TagECap := STRUCT_TYPE {
    "tag"  :: Bool ;
    "ecap" :: ECap }.

  Definition CAndPerm (tag : ty Bool) (ecap : ty ECap) (cs2Addr : ty Data) : LetExpr ty TagECap :=
    LetE maskBits : Bit (kindSize CapPerms) <-
      TruncLsb (Xlen - kindSize CapPerms) (kindSize CapPerms) #cs2Addr ;
    LetE maskVal : CapPerms <- FromBit CapPerms #maskBits ;
    LetE oldPerms : CapPerms <- ##ecap`"perms" ;
    LetE rawMask : CapPerms <- And [ ##oldPerms; #maskVal ] ;
    LetE newPerms : CapPerms <- fixPerms rawMask ;
    LetE sealed : Bool <- isSealed ecap ;
    LetE maskAllOnesNonGL : Bool <- isAllOnes (#maskVal `{ "GL" <- ConstTBool true }) ;
    LetE keepTag : Bool <- Or [ Not #sealed; #maskAllOnesNonGL ] ;
    LetE outTag : Bool <- And [ #tag; #keepTag ] ;
    LetE outECap : ECap <- ##ecap `{ "perms" <- #newPerms } ;
    @RetE _ TagECap (STRUCT { "tag" ::= #outTag; "ecap" ::= #outECap }).

  Definition SealerUnsealer (isUnseal : ty Bool) (inBounds tag : ty Bool) (ecap : ty ECap) (cs2 : ty FullECapWithTag)
  : LetExpr ty TagECap :=
    LetE ecap2 : ECap <- ##cs2`"ecap" ;
    LetE perms1 : CapPerms <- ##ecap`"perms" ;
    LetE perms2 : CapPerms <- ##ecap2`"perms" ;
    LetE sealed1 : Bool <- isSealed ecap ;
    LetE sealed2 : Bool <- isSealed ecap2 ;
    LetE cs2Addr : Addr <- ##cs2`"addr" ;
    LetE cs2Tag : Bool <- ##cs2`"tag" ;
    LetE otype1 : Bit CapOTypeSz <- getFullOType ecap ;
    LetE sealRange : Bool <- ITE (##perms1`"EX")
                               (exOTypes cs2Addr)
                               (nonExOTypes cs2Addr) ;
    LetE permit : Bool <- ITE #isUnseal
                            (And [ #sealed1; ##perms2`"US"; Not (isSentry otype1) ])
                            (And [ Not #sealed1; ##perms2`"SE"; #sealRange ]) ;
    LetE outTag : Bool <- And [ #tag; #cs2Tag; #inBounds; Not #sealed2; #permit ] ;
    LetE outOType : Bit CapcOTypeSz <-
      ITE0 (Not #isUnseal) (TruncLsb (AddrSz - CapcOTypeSz) CapcOTypeSz #cs2Addr) ;
    LetE outGL : Bool <- ITE #isUnseal (And [ ##perms1`"GL"; ##perms2`"GL" ]) (##perms1`"GL") ;
    LetE outPerms : CapPerms <- ##perms1 `{ "GL" <- #outGL } ;
    LetE outECap : ECap <- ##ecap `{ "cOType" <- #outOType } `{ "perms" <- #outPerms } ;
    @RetE _ TagECap (STRUCT { "tag" ::= #outTag; "ecap" ::= #outECap }).

  Definition BoundsRes := STRUCT_TYPE {
    "m" :: Bit CapBSz ;
    "cE" :: Bit ExpSz ;
    "base" :: Bit (AddrSz + 1) ;
    "top" :: Bit (AddrSz + 2) ;
    "cram" :: Bit (AddrSz + 1) ;
    "length" :: Bit (AddrSz + 1) ;
    "exact" :: Bool }.

  (*  ===================================================================
      CSETBOUNDS ALGORITHM & INFORMAL PROOF OF CORRECTNESS
      ===================================================================

      Problem Statement (for the non RoundDown case):
      Given input base (AddrSz bits) and length (AddrSz bits),
      compute mantissa m (CapBSz bits), exponent e (LgAddrSz bits) s.t.:
        1) outBase = floor(base / 2^e) * 2^e <= base
        2) outLength = m * 2^e, and outBase + outLength >= base + length
        3) outBase + (m - 1) * 2^e < base + length
        4) MSB of m is 1 unless e is 0.

      ALGORITHM DEFINITION:

      Step 1: Initial Canonical Exponent Selection & Sub-Algorithm
        Sub-Algorithm to obtain e_init:
          Let lenTrunc : Bit (AddrSz - CapBSz) = floor(length / 2^CapBSz).
          Let clz : Bit LgAddrSz = countLeadingZeros(lenTrunc).
          Let e_init : Bit LgAddrSz = (AddrSz + 1 - CapBSz) - clz.

        Bit-Width Justifications:
          - lenTrunc: length is AddrSz bits. Right shift by CapBSz leaves AddrSz - CapBSz bits.
          - clz, e_init: Since CapBSz >= 2, lenTrunc width W = AddrSz - CapBSz < AddrSz = 2^LgAddrSz.
           Thus max count W <= 2^LgAddrSz - 1, fitting in LgAddrSz bits.

        Condition Satisfied:
          if length < 2^CapBSz, then e_init = 0
          if length >= 2^CapBSz, then 2^e_init > length / 2^CapBSz >= 2^(e_init - 1).

        Proof of Condition:
          Let W = AddrSz - CapBSz be bit-width of lenTrunc.
          - If lenTrunc == 0 (length < 2^CapBSz): clz = W implies e_init = 0.
          - If lenTrunc >= 1 (length >= 2^CapBSz): Top '1' bit of lenTrunc is at index
            (W - 1) - clz = e_init - 2. Thus 2^(e_init - 1) <= lenTrunc <= 2^e_init - 1 < 2^e_init.
            Since lenTrunc = floor(length / 2^CapBSz) <= length / 2^CapBSz, we have:
              length / 2^CapBSz >= lenTrunc >= 2^(e_init - 1).
            And since length / 2^CapBSz < lenTrunc + 1 (lenTrunc is the floor(length/2^CapBSz)) <= 2^e_init,
              we strictly have: length / 2^CapBSz < 2^e_init.
            Thus 2^e_init > length / 2^CapBSz >= 2^(e_init - 1). (QED)

      Step 2: Base Candidate & Unaligned Remainders
        Let d : Bit (CapBSz + 1) = floor(length / 2^e_init).
        Let base_mod_e : Bit (AddrSz + 2 - CapBSz) = base mod 2^e_init.
        Let length_mod_e : Bit (AddrSz + 2 - CapBSz) = length mod 2^e_init.
        Let sum_mod_e : Bit (AddrSz + 2 - CapBSz) = base_mod_e + length_mod_e.
        Let iCeil : Bit 2 = ceil(sum_mod_e / 2^e_init).
        Let m_raw : Bit (CapBSz + 1) = d + iCeil.

        Bit-Width Justifications:
          - d: By Step 1 proof, length / 2^e_init < 2^CapBSz, so d <= 2^CapBSz - 1.
          - remainders: Since clz >= 0, max e_init = AddrSz + 1 - CapBSz.
                        Moduli at 2^e_init are strictly < 2^e_init,
            fitting in AddrSz + 1 - CapBSz bits; their sum needs + 1 carry bit (AddrSz + 2 - CapBSz bits total).
          - iCeil: sum_mod_e / 2^e_init < 2, so ceil <= 2 (2 bits).
          - m_raw: max(d) + max(iCeil) = 2^CapBSz + 1, fitting in CapBSz + 1 bits.

        Condition Satisfied:
          floor(base / 2^e_init) * 2^e_init + m_raw * 2^e_init >= base + length.

        Proof of Condition:
          Let c1_base = floor(base / 2^e_init) * 2^e_init.
          By standard remainder definitions:
            base = c1_base + base_mod_e
            length = d * 2^e_init + length_mod_e.
          Summing these exact inputs: base + length = c1_base + d * 2^e_init + sum_mod_e.
          Since iCeil = ceil(sum_mod_e / 2^e_init), we have iCeil * 2^e_init >= sum_mod_e.
          Adding c1_base + d * 2^e_init to both sides yields:
            c1_base + (d + iCeil) * 2^e_init >= base + length.
          Substituting m_raw = d + iCeil proves c1_base + m_raw * 2^e_init >= base + length. (QED)

      Step 3: Normalization & Base Parity Inspection
        Let b_e : Bit 1 = (base / 2^e_init) mod 2  (bit e_init of base).
        Let isOverflow : Bool = (m_raw >= 2^CapBSz).

        Final Exponent Output (e : Bit LgAddrSz):
          Let e_unsat : Bit LgAddrSz = e_init + 1  if isOverflow else  e_init
          e : Bit LgAddrSz = AddrSz + 1 - CapBSz  if (e_unsat > AddrSz - CapBSz) else  e_unsat

        Final Mantissa Output (m : Bit CapBSz):
          if not isOverflow:
            m : Bit CapBSz = TruncLsb CapBSz m_raw
          else:
            m : Bit CapBSz = 2^(CapBSz - 1) + (1 if (m_raw + b_e > 2^CapBSz) else 0)

        Conditions Satisfied:
          0) if isOverflow then m = ceil((m_raw + b_e) / 2) else m = m_raw
          1) outBase = floor(base / 2^e) * 2^e <= base
          2) outLength = m * 2^e, and outBase + m * 2^e >= base + length
          3) outBase + (m - 1) * 2^e < base + length
          4) MSB of m is 1 unless e is 0.

        Proofs of Conditions:
          0) Trivial for non overflow case.
             For overflow case, by checking all cases of m_raw in {2^CapBSz, 2^CapBSz + 1} and b_e in {0, 1},
               m is algebraically identical to ceil((m_raw + b_e) / 2).
          1) Lower Bound: By properties of integer division floor, floor(X) <= X. (QED)
          2) Upper Bound:
              Let c1_base = floor(base / 2^e_init) * 2^e_init.
              If not isOverflow (e = e_init, m = m_raw): outBase = c1_base.
                By Step 2 proof, c1_base + m_raw * 2^e_init >= base + length. (QED)
              If isOverflow (e = e_init + 1, 2^e = 2 * 2^e_init):
                By parity shift, outBase = c1_base - b_e * 2^e_init.
                Thus outBase + outLength = c1_base - b_e * 2^e_init + m * (2 * 2^e_init).
                By definition of ceiling, ceil(X) >= X. Letting X = (m_raw + b_e) / 2,
                  we have m >= (m_raw + b_e) / 2.
                Multiplying both sides of this inequality by 2 yields 2 * m >= m_raw + b_e.
                Substituting yields outBase + outLength >= c1_base + m_raw * 2^e_init >= base + length. (QED)
          3) Minimality:
              We prove outBase + (m - 1) * 2^e < base + length for both execution cases:
              - Case 1 (not isOverflow, e = e_init, m = d + iCeil, outBase = c1_base):
                  outBase + (m - 1) * 2^e_init = c1_base + d * 2^e_init + (iCeil - 1) * 2^e_init.
                  Since base + length = c1_base + d * 2^e_init + sum_mod_e, difference is:
                  (iCeil - 1) * 2^e_init - sum_mod_e.
                  Since iCeil = ceil(sum_mod_e / 2^e_init), strictly (iCeil - 1) * 2^e_init < sum_mod_e.
                  Thus outBase + (m - 1) * 2^e < base + length. (QED)
              - Case 2 (isOverflow, e = e_init + 1, granularity 2 * 2^e_init, outBase = c1_base - b_e * 2^e_init):
                  Since m = ceil((m_raw + b_e) / 2), strictly 2 * (m - 1) < m_raw + b_e.
                  Thus outLength = (m - 1) * (2 * 2^e_init) < (m_raw + b_e) * 2^e_init.
                  Summing outBase + outLength strictly yields < c1_base + m_raw * 2^e_init.
                  By Case 1 proof, any multiple below m_raw * 2^e_init strictly falls short of base + length. (QED)
          4) Normalization Form:
              For any CapBSz-bit integer m, MSB is 1 iff m >= 2^(CapBSz - 1). Assume e > 0.
              If not isOverflow: e = e_init > 0. By Step 1 proof, length / 2^CapBSz >= 2^(e_init - 1),
                implying length / 2^e_init >= 2^(CapBSz - 1). Thus m = m_raw >= d >= 2^(CapBSz - 1).
              If isOverflow: By Step 3 formula, m >= 2^(CapBSz - 1). Thus MSB is strictly 1. (QED)

      The RoundDown variation is a minor change to the above (outLength should be less than input length):
        Given base alignment 2^e_b (e_b trailing zeros), exact base retention requires e_init <= e_b.
        - If e_b <= e_init-1: length / 2^e_b >= 2^CapBSz overflows mantissa. To maximize length <= input,
          we set e = e_b and saturate m = 2^CapBSz - 1. MSB is strictly 1. (QED)
        - If e_b >= e_init: base is aligned to 2^e_init. We set e = e_init and m = d <= length / 2^e_init.
          By Step 1 of the previous proof, d >= 2^(CapBSz - 1), so MSB is strictly 1. (QED)
   *)

  Definition Bounds (isRoundDown : ty Bool) (base length : ty Addr) : LetExpr ty BoundsRes :=
    ( LetE lenTrunc : Bit (AddrSz - CapBSz) <- TruncMsb (AddrSz - CapBSz) CapBSz #length;
      LETE clz: Bit ExpSz <- countLeadingZerosArray (mkBoolArray (AddrSz - CapBSz) #lenTrunc) _;
      LetE e_init: Bit ExpSz <- Add [$(AddrSz + 1 - CapBSz); Not #clz];
      LetE d : Bit (CapBSz + 1) <- TruncLsb (AddrSz - CapBSz - 1) (CapBSz + 1) (Srl #length #e_init);
      LetE mask_e : Bit (AddrSz + 2 - CapBSz) <- Not (Sll $(-1) #e_init);
      LetE base_mod_e : Bit (AddrSz + 2 - CapBSz) <-
                          And [TruncLsb (CapBSz - 2) (AddrSz + 2 - CapBSz) #base; #mask_e];
      LetE length_mod_e : Bit (AddrSz + 2 - CapBSz) <-
                            And [TruncLsb (CapBSz - 2) (AddrSz + 2 - CapBSz) #length; #mask_e];
      LetE sum_mod_e : Bit (AddrSz + 2 - CapBSz) <- Add [#base_mod_e; #length_mod_e];
      LetE iFloor : Bit 2 <- TruncLsb (AddrSz - CapBSz) 2 (Srl #sum_mod_e #e_init);
      LetE lost_sum : Bool <- isNotZero (And [#sum_mod_e; #mask_e]);
      LetE iCeil : Bit 2 <- Add [#iFloor; ZeroExtendTo 2 (ToBit #lost_sum)];
      LetE m_raw : Bit (CapBSz + 1) <- Add [#d; ZeroExtend (CapBSz-1) #iCeil];

      LetE b_e : Bool <- (mkBoolArray AddrSz #base) @[ #e_init ];
      LetE isOverflow : Bool <- FromBit Bool (TruncMsb 1 CapBSz #m_raw);
      LetE e_unsat : Bit ExpSz <- Add [#e_init; ITE #isOverflow $1 $0];
      LetE isESaturated : Bool <- Ugt #e_unsat $(AddrSz - CapBSz);
      LetE e_normal : Bit ExpSz <- ITE #isESaturated $(AddrSz + 1 - CapBSz) #e_unsat;

      LetE m_raw_lsb : Bool <- FromBit Bool (TruncLsb CapBSz 1 #m_raw);
      LetE inc_ovf : Bool <- Or [#m_raw_lsb; #b_e];
      LetE m_ovf : Bit CapBSz <-
        {< Const _ (Bit (CapBSz - 1)) (Zmod.of_Z _ (2^(CapBSz - 2))), ToBit #inc_ovf >};
      LetE m_normal : Bit CapBSz <- ITE #isOverflow #m_ovf (TruncLsb 1 CapBSz #m_raw);

      LETE e_b: Bit ExpSz <- countTrailingZerosArray (mkBoolArray AddrSz #base) _;
      LetE pick_b: Bool <- Ult #e_b #e_init;
      LetE e_roundDown: Bit ExpSz <- ITE #pick_b #e_b #e_init;
      LetE m_roundDown: Bit CapBSz <-
        ITE #pick_b (Const ty (Bit CapBSz) (InvDefault _)) (TruncLsb 1 CapBSz #d);

      LetE ef: Bit ExpSz <- ITE #isRoundDown #e_roundDown #e_normal;
      LetE mf: Bit CapBSz <- ITE #isRoundDown #m_roundDown #m_normal;

      LetE cram: Bit (AddrSz + 1) <- Sll $(-1) #ef;
      LetE outBase : Bit (AddrSz + 1) <- And [ZeroExtend 1 #base; #cram];
      LetE outLen: Bit (AddrSz + 1) <- Sll (ZeroExtendTo (AddrSz + 1) #mf) #ef;
      LetE outTop : Bit (AddrSz + 2) <- Add [ZeroExtendTo (AddrSz + 2) #outBase; ZeroExtendTo (AddrSz + 2) #outLen] ;
      LetE cE : Bit ExpSz <- ITE (And [isZero #ef; isNotZero (TruncMsb 1 (CapBSz - 1) #mf)])
                               (ConstBit (InvDefault _))
                               #ef;
      LetE mask_ef : Addr <- TruncLsb 1 AddrSz (Not #cram);
      LetE base_mod_ef : Bit AddrSz <- And [#base; #mask_ef];
      LetE length_mod_ef : Bit AddrSz <- And [#length; #mask_ef];
      @RetE _ BoundsRes (STRUCT {
                          "m" ::= #mf;
                          "cE" ::= #cE;
                          "base" ::= #outBase;
                          "top" ::= #outTop;
                          "cram" ::= #cram;
                          "length" ::= #outLen;
                          "exact" ::= And [isZero #base_mod_ef; isZero #length_mod_ef] })).

  Definition BoundsTag (instIsExact inBounds boundsAreExact : ty Bool) : LetExpr ty Bool :=
    @RetE _ Bool (And [ #inBounds; Or [ Not #instIsExact; #boundsAreExact ] ]).

  Definition Saturater (isBase isTop isLen : ty Bool)
                       (base : ty (Bit (AddrSz + 1))) (top : ty (Bit (AddrSz + 2)))
                       (sub : ty (Bit AddrSz))
  : LetExpr ty (Bit Xlen) :=
    LetE T31 : Bool <- FromBit Bool (TruncMsb 1 (AddrSz - 1) (TruncLsb 2 AddrSz #top)) ;
    LetE B31 : Bool <- FromBit Bool (TruncMsb 1 (AddrSz - 1) (TruncLsb 1 AddrSz #base)) ;
    LetE S31 : Bool <- FromBit Bool (TruncMsb 1 (AddrSz - 1) #sub) ;
    LetE borrow : Bool <- ITE (Xor [ #T31; #B31 ]) #B31 #S31 ;
    LetE top_hi : Bit 2 <- TruncMsb 2 AddrSz #top ;
    LetE base_hi : Bit 2 <- ZeroExtend 1 (TruncMsb 1 AddrSz #base) ;
    LetE borrow_bit : Bit 2 <- ZeroExtend 1 (ToBit #borrow) ;
    LetE isSaturatedLen : Bool <- Ugt #top_hi (Add [ #base_hi; #borrow_bit ]) ;
    LetE isSaturatedTop : Bool <- isNotZero (TruncMsb 2 AddrSz #top) ;
    LetE isSaturatedBase : Bool <- isNotZero (TruncMsb 1 AddrSz #base) ;
    LetE isSaturated : Bool <-
      caseDefault [ (#isBase, #isSaturatedBase) ;
                    (#isTop, #isSaturatedTop) ]
        #isSaturatedLen ;
    LetE rawData : Bit AddrSz <-
      caseDefault (k := Bit AddrSz) [
          (#isBase, TruncLsb 1 AddrSz #base) ;
          (#isTop, TruncLsb 2 AddrSz #top) ]
        #sub ;
    @RetE _ (Bit Xlen) (ITE #isSaturated (Const ty (Bit Xlen) (InvDefault _)) #rawData).

  (* If isArith is set for left shift, results are wrong *)
  Definition Shifter (inst : ty Inst) (data : ty (Bit Xlen)) (shamt : ty (Bit LgXlen))
  : LetExpr ty (Bit Xlen) :=
    ( let rev e := ToBit (ArrayReverse (FromBit (Array (Z.to_nat Xlen) Bool) e)) in
      LetE isRight : Bool <- FromBit Bool (#inst`[14:14]) ;
      LetE isArith : Bool <- FromBit Bool (#inst`[30:30]) ;
      LetE inpVal : Bit Xlen <- ITE #isRight #data (rev #data) ;
      LetE signBit : Bit 1 <-
        ITE #isArith (TruncMsb 1 (Xlen - 1) #inpVal) (Const ty (Bit 1) Zmod.zero) ;
      LetE extVal : Bit (Xlen + 1) <- {< #signBit, #inpVal >} ;
      LetE shiftedExt : Bit (Xlen + 1) <- Sra #extVal #shamt ;
      LetE shiftedXlen : Bit Xlen <- TruncLsb 1 Xlen #shiftedExt ;
      @RetE _ (Bit Xlen) (ITE #isRight #shiftedXlen (rev #shiftedXlen))
    ).

  Definition AdderBeforeRepCheck (base : ty (Bit (AddrSz + 1))) (exp : ty (Bit ExpSz)) : LetExpr ty (Bit (AddrSz + 2)) :=
    LetE shifted : Bit (AddrSz + 2 - CapBSz) <- Sll $1 #exp ;
    LetE shifter : Bit (AddrSz + 2) <- {< #shifted, Const ty (Bit CapBSz) Zmod.zero >} ;
    LetE repLimit : Bit (AddrSz + 2) <- Add [ (ZeroExtend 1 #base): Expr ty (Bit (AddrSz + 2)); #shifter ];
    RetE #repLimit.

  Definition ComparatorOut := STRUCT_TYPE {
    "lt" :: Bool ;
    "eq" :: Bool }.

  Definition ComparatorTopOrRep (checkLte : ty Bool) (addr topRep : ty (Bit (AddrSz + 2))) : LetExpr ty ComparatorOut :=
    LetE ltRes : Bool <- Ult #addr #topRep;
    LetE eqRes : Bool <- Eq #addr #topRep;
    LetE lteRes : Bool <- Or [ #ltRes; #eqRes ];
    LetE outLt : Bool <- ITE #checkLte #lteRes #ltRes;
    @RetE _ ComparatorOut (STRUCT { "lt" ::= #outLt; "eq" ::= #eqRes }).

  Definition ComparatorBase (addr base : ty (Bit (AddrSz + 1))) : LetExpr ty Bool :=
    LetE geRes : Bool <- Uge #addr #base;
    RetE #geRes.

  Definition AddrBoundsCheck (tag topLt baseGe : ty Bool) (ecap : ty ECap) : LetExpr ty Bool :=
    LetE inBounds : Bool <- And [ #topLt; #baseGe ];
    @RetE _ Bool (And [ #tag; #inBounds; Not (isSealed ecap) ]).

  Definition CapSubset (topLe baseGe tag1 tag2 : ty Bool) (perms1 perms2 : ty CapPerms) : LetExpr ty Bool :=
    LetE pAnd : CapPerms <- And [ #perms1; #perms2 ];
    LetE pEq : Bool <- Eq #pAnd #perms2;
    @RetE _ Bool (And [ #tag1; #tag2; #topLe; #baseGe; #pEq ]).

  Definition CapEq (addrEq tag1 tag2 : ty Bool) (ecap1 ecap2 : ty ECap) : LetExpr ty Bool :=
    LetE metaEq : Bool <- Eq #ecap1 #ecap2;
    LetE tagsEq : Bool <- Eq #tag1 #tag2;
    @RetE _ Bool (And [ #addrEq; #metaEq; #tagsEq ]).

  Definition ScrSanitizer (tag : ty Bool) (addr : ty (Bit AddrSz)) (inst : ty Inst)
  : LetExpr ty Bool :=
    LetE scrIdx : Bit ScrAddrSz <- getScr inst ;
    LetE isSpecialPcc : Bool <- Or [ Eq #scrIdx $(getScrAddr "MePcc"%string) ;
                                     Eq #scrIdx $(getScrAddr "Mtcc"%string) ;
                                     Eq #scrIdx $(getScrAddr "MiPcc"%string) ;
                                     Eq #scrIdx $(getScrAddr "Mitcc"%string) ] ;
    LetE lsbZero : Bool <-
      Eq (TruncLsb (AddrSz - 1) 1 #addr) (Const ty (Bit 1) Zmod.zero) ;
    LetE keepTag : Bool <- Or [ Not #isSpecialPcc; #lsbZero ] ;
    @RetE _ Bool (And [ #tag; #keepTag ]).

  Definition LoadStore (cs1Perms cs2Perms : ty CapPerms)
                       (memSize : ty (Bit LgLgNumBytesFullCapSz))
                       (isUnsigned isLoad isStore : ty Bool)
                       (storeTag : ty Bool)
                       (storeCap : ty Cap)
                       (storeData : ty Addr)
  : LetExpr ty MemPayload :=
    LetE isLM : Bool <- And [ #isLoad ; ##cs1Perms`"LM" ] ;
    LetE isLG : Bool <- And [ #isLoad ; ##cs1Perms`"LG" ] ;
    LetE isMC : Bool <- And [ #isLoad ; ##cs1Perms`"MC" ] ;
    LetE isUnsig : Bool <- And [ #isLoad ; #isUnsigned ] ;
    LetE loadOpVal : LoadOp <- STRUCT {
      "isUnsigned" ::= #isUnsig ;
      "isLM"       ::= #isLM ;
      "isLG"       ::= #isLG ;
      "isMC"       ::= #isMC
    } ;
    LetE canStoreTag : Bool <- Or [ ##cs1Perms`"SL" ; ##cs2Perms`"GL" ] ;
    LetE finalStoreTag : Bool <- And [ #storeTag ; #canStoreTag ] ;
    LetE storeCapVal : FullCapWithTag <- STRUCT {
      "tag"  ::= #finalStoreTag ;
      "cap"  ::= #storeCap ;
      "addr" ::= #storeData
    } ;
    LetE loadOrStoreKind : LoadOrStoreKind <- ITE #isStore
      (UNION (LoadOrStoreType, "Store" ::= #storeCapVal))
      (UNION (LoadOrStoreType, "Load" ::= #loadOpVal)) ;
    LetE memOpVal : MemPayload <- STRUCT {
      "memSize"     ::= #memSize ;
      "memOp"       ::= #loadOrStoreKind
    } ;
    RetE #memOpVal.


  Definition EncodeCap (ecap: ty ECap) : LetExpr ty Cap :=
      ( LetE decodedPerms <- #ecap`"perms";
        LetE perms <- encodePerms decodedPerms;
        LetE cE <- #ecap`"cE";
        LetE E <- get_E_from_cE cE;
        LetE ECorrected <- get_ECorrected_from_E E;
        LetE B <- TruncLsb (AddrSz + 1 - CapBSz) CapBSz (Srl (#ecap`"base") #ECorrected);
        LetE T <- TruncLsb (AddrSz + 2 - CapBSz) CapBSz (Srl (#ecap`"top") #ECorrected);
        LETE cE <- get_cE_from_E_T_B E T B;
        LetE cT <- get_cT_from_T T;
        @RetE _ Cap (STRUCT {
                         "R" ::= #ecap`"R";
                         "p" ::= #perms;
                         "cOType" ::= #ecap`"cOType";
                         "cE" ::= #cE;
                         "cT" ::= #cT;
                         "B" ::= #B })).

  Definition DecodeCap (cap: ty Cap) (addr: ty Addr) : LetExpr ty ECap :=
      ( LetE encodedPerms <- #cap`"p";
        LETE perms <- decodePerms encodedPerms;
        LetE cap_cE <- #cap`"cE";
        LetE cap_cT <- #cap`"cT";
        LetE cap_B <- #cap`"B";
        LetE E <- get_E_from_cE cap_cE;
        LetE ECorrected <- get_ECorrected_from_E E;
        LETE T <- get_T_from_cE_cT_B cap_cE cap_cT cap_B;
        LETE base_top <- get_base_top_from_ECorrected_T_B addr ECorrected T cap_B;
        @RetE _ ECap (STRUCT {
                          "R" ::= ##cap`"R";
                          "perms" ::= #perms;
                          "cOType" ::= #cap`"cOType";
                          "cE" ::= #cap_cE;
                          "top" ::= #base_top`"top";
                          "base" ::= #base_top`"base" })).

  Definition DataMem (isLoad isStore isFence : ty Bool)
                     (cs1Perms cs2Perms : ty CapPerms)
                     (inst : ty (Bit Xlen))
                     (storeTag : ty Bool)
                     (storeCap : ty Cap)
                     (cs2Addr : ty Addr)
  : LetExpr ty (Option MemFenceUnion) :=
    LetE memSize : Bit LgLgNumBytesFullCapSz <- getMemSize inst ;
    LetE loadIsUnsigned : Bool <- FromBit Bool (#inst`[14:14]) ;
    LetE isFenceI : Bool <- isNotZero (#inst`[12:12]) ;
    LetE isTso : Bool <- isNotZero (#inst`[31:31]) ;
    LetE pred_r : Bool <- isNotZero (#inst`[25:25]) ;
    LetE pred_w : Bool <- isNotZero (#inst`[24:24]) ;
    LetE succ_r : Bool <- isNotZero (#inst`[21:21]) ;
    LetE succ_w : Bool <- isNotZero (#inst`[20:20]) ;
    LetE rr : Bool <- And [ #pred_r ; #succ_r ] ;
    LetE rw : Bool <- And [ #pred_r ; #succ_w ] ;
    LetE wr : Bool <- And [ Not #isTso ; #pred_w ; #succ_r ] ;
    LetE ww : Bool <- And [ #pred_w ; #succ_w ] ;
    LetE fenceVal : FenceOp <- STRUCT {
      "RR"       ::= #rr ;
      "RW"       ::= #rw ;
      "WR"       ::= #wr ;
      "WW"       ::= #ww ;
      "FenceI"   ::= #isFenceI
    } ;
    LETE memOpVal : MemPayload <- LoadStore cs1Perms cs2Perms memSize loadIsUnsigned isLoad isStore storeTag storeCap cs2Addr ;
    LetE memFenceVal : MemFenceUnion <-
      ITE #isFence
          (UNION (MemFenceType, "Fence" ::= #fenceVal))
          (UNION (MemFenceType, "Mem"   ::= #memOpVal)) ;
    LetE isDataMem : Bool <- Or [ #isLoad ; #isStore ; #isFence ] ;
    @RetE _ (Option MemFenceUnion) (STRUCT { "data" ::= #memFenceVal; "valid" ::= #isDataMem }).

  Definition MulDiv (isMulDiv : ty Bool)
                    (inst : ty (Bit Xlen))
                    (cs2Addr : ty Addr)
  : LetExpr ty (Option MulDivUnion) :=
    LetE isDiv          : Bool <- FromBit Bool (#inst`[14:14]) ;
    LetE isMulHigh      : Bool <- isNotZero (#inst`[13:12]) ;
    LetE isMulOp1Signed : Bool <- Or [ Eq (#inst`[13:12]) $1; Eq (#inst`[13:12]) $2 ] ;
    LetE isMulOp2Signed : Bool <- Eq (#inst`[13:12]) $1 ;
    LetE isDivRem       : Bool <- FromBit Bool (#inst`[13:13]) ;
    LetE divIsUnsigned  : Bool <- FromBit Bool (#inst`[12:12]) ;

    LetE mulVal : MulOp <- STRUCT {
      "op2"       ::= #cs2Addr ;
      "isHigh"    ::= #isMulHigh ;
      "op1Signed" ::= #isMulOp1Signed ;
      "op2Signed" ::= #isMulOp2Signed
    } ;
    LetE divVal : DivOp <- STRUCT {
      "op2"        ::= #cs2Addr ;
      "isUnsigned" ::= #divIsUnsigned ;
      "isRem"      ::= #isDivRem
    } ;
    LetE mulDivVal : MulDivUnion <-
      ITE (Not #isDiv)
          (UNION (MulDivType, "Mul" ::= #mulVal))
          (UNION (MulDivType, "Div" ::= #divVal)) ;
    @RetE _ (Option MulDivUnion) (STRUCT { "data" ::= #mulDivVal; "valid" ::= #isMulDiv }).

  Definition MemException (isStore : ty Bool)
                          (cs1Tag : ty Bool)
                          (ecap : ty ECap)
                          (cs1Idx : ty (Bit RegIdxSz))
                          (inBounds : ty Bool)
                          (addr : ty Addr)
                          (memSize : ty (Bit LgLgNumBytesFullCapSz))
  : LetExpr ty (Option ExceptionInfo) :=
    LetE cs1Perms  : CapPerms       <- ##ecap`"perms" ;
    LetE cs1Sealed : Bool           <- isSealed ecap ;

    LetE isCap : Bool <- Eq #memSize $LgNumBytesFullCapSz ;

    (* 1. Exception Conditions (in Priority Order) *)
    LetE tagExc      : Bool <- Not #cs1Tag ;
    LetE sealExc     : Bool <- #cs1Sealed ;
    LetE hasPerm     : Bool <- ITE #isStore (##cs1Perms`"SD") (##cs1Perms`"LD") ;
    LetE permExc     : Bool <- Not #hasPerm ;
    LetE storeCapExc : Bool <- And [ #isStore; #isCap; Not (##cs1Perms`"MC") ] ;
    LetE boundsExc   : Bool <- Not #inBounds ;
    LetE alignExc    : Bool <- And [ #isCap; isNotZero (TruncLsb TagAddrWidth LgNumBytesFullCapSz #addr) ] ; (* Misaligned ONLY for caps *)

    (* 2. Payload & ExceptionInfo Constructors *)
    LetE permCause   : Bit 5 <- ITE #isStore $CapEx_PermitStoreViolation $CapEx_PermitLoadViolation ;
    LetE alignMcause : Bit 5 <- ITE #isStore $EXC_StoreAddrAlign $EXC_LoadAddrAlign ;

    (* 3. Strict Priority Chain returning Option ExceptionInfo directly *)
    RetE (
      ITE #tagExc
        (mkSome (mkExceptionInfo $EXC_CHERI (mkCheriMtval (ConstBool false) #cs1Idx $CapEx_TagViolation)))
        (ITE #sealExc
          (mkSome (mkExceptionInfo $EXC_CHERI (mkCheriMtval (ConstBool false) #cs1Idx $CapEx_SealViolation)))
          (ITE #permExc
            (mkSome (mkExceptionInfo $EXC_CHERI (mkCheriMtval (ConstBool false) #cs1Idx #permCause)))
            (ITE #storeCapExc
              (mkSome (mkExceptionInfo $EXC_CHERI (mkCheriMtval (ConstBool false) #cs1Idx $CapEx_PermitStoreCapViolation)))
              (ITE #boundsExc
                (mkSome (mkExceptionInfo $EXC_CHERI (mkCheriMtval (ConstBool false) #cs1Idx $CapEx_BoundsViolation)))
                (ITE #alignExc
                  (mkSome (mkExceptionInfo #alignMcause (mkCheriMtval (ConstBool false) #cs1Idx $0)))
                  (mkNone ty))))))
    ).

  Definition ExceptionUnit (isECall isEBreak isLoad isStore : ty Bool)
                           (fetchExc : ty FetchException)
                           (decodeExc : ty DecodeException)
                           (inst : ty (Bit Xlen))
                           (cs1Tag : ty Bool)
                           (cs1ECap : ty ECap)
                           (inBounds : ty Bool)
                           (addr : ty Addr)
  : LetExpr ty (Option ExceptionInfo) :=
    LetE fetchTag      : Bool <- ##fetchExc`"tag" ;
    LetE fetchSeal     : Bool <- ##fetchExc`"seal" ;
    LetE fetchExecPerm : Bool <- ##fetchExc`"perm" ;
    LetE fetchBounds   : Bool <- ##fetchExc`"bounds" ;

    LetE illegalInst   : Bool <- ##decodeExc`"illegal" ;
    LetE asrViolation  : Bool <- ##decodeExc`"asr" ;
    LetE scrIdx        : Bit RegIdxSz <- getScr inst ;
    LetE cs1Idx        : Bit RegIdxSz <- getCs1 inst ;
    LetE memSize       : Bit LgLgNumBytesFullCapSz <- getMemSize inst ;
    LETE memExcOut     : Option ExceptionInfo <-
      MemException isStore cs1Tag cs1ECap cs1Idx inBounds addr memSize ;

    LetE isMemOp : Bool <- Or [ #isLoad; #isStore ] ;

    (* 1. Fetch Mtval payloads (S = false, RegIdx = 0) *)
    LetE mtvalFetchTag  : CheriMtval <- mkCheriMtval (ConstBool false) $0 $CapEx_TagViolation ;
    LetE mtvalFetchSeal : CheriMtval <- mkCheriMtval (ConstBool false) $0 $CapEx_SealViolation ;
    LetE mtvalFetchExec : CheriMtval <- mkCheriMtval (ConstBool false) $0 $CapEx_PermitExecuteViolation ;
    LetE mtvalFetchBnds : CheriMtval <- mkCheriMtval (ConstBool false) $0 $CapEx_BoundsViolation ;

    (* 2. Decoder & System Mtval payloads *)
    LetE mtvalZero      : CheriMtval <- mkCheriMtval (ConstBool false) $0 $0 ;
    LetE mtvalAsr       : CheriMtval <- mkCheriMtval (ConstBool true) #scrIdx $CapEx_AccessSystemRegsViolation ;

    LetE otherExc : Option ExceptionInfo <-
      Or [ ITE0 #isMemOp #memExcOut ;
           ITE0 #isECall (mkSome (mkExceptionInfo $EXC_ECallM #mtvalZero)) ;
           ITE0 #isEBreak (mkSome (mkExceptionInfo $EXC_Breakpoint #mtvalZero)) ] ;

    (* 3. Strict Priority Cascade *)
    RetE (
      ITE #fetchTag
        (mkSome (mkExceptionInfo $EXC_CHERI #mtvalFetchTag))
        (ITE #fetchSeal
          (mkSome (mkExceptionInfo $EXC_CHERI #mtvalFetchSeal))
          (ITE #fetchExecPerm
            (mkSome (mkExceptionInfo $EXC_CHERI #mtvalFetchExec))
            (ITE #fetchBounds
              (mkSome (mkExceptionInfo $EXC_CHERI #mtvalFetchBnds))
              (ITE #illegalInst
                (mkSome (mkExceptionInfo $EXC_IllegalInst #mtvalZero))
                (ITE #asrViolation
                  (mkSome (mkExceptionInfo $EXC_CHERI #mtvalAsr))
                  #otherExc)))))
    ).

  (* An exception that needs no datapath result: a fetch or decode exception, ECALL or EBREAK.
   * This is the valid bit of ExceptionUnit without its Load/Store exceptions, which wait for
   * AdderBeforeBoundsCheck and AddrBoundsCheck. *)
  Definition NonMemException (isECall isEBreak : ty Bool)
                             (fetchExc : ty FetchException)
                             (decodeExc : ty DecodeException)
  : LetExpr ty Bool :=
    @RetE _ Bool
      (Or [ ##fetchExc`"tag" ; ##fetchExc`"seal" ; ##fetchExc`"perm" ; ##fetchExc`"bounds" ;
            ##decodeExc`"illegal" ; ##decodeExc`"asr" ;
            #isECall ; #isEBreak ]).

  Definition ControlFlow (isMret isCjal isCjalr isBranch : ty Bool)
                    (isCond : ty Bool)
                    (addrIn : ty Addr)
                    (inBounds cjalrTag : ty Bool) (cjalrEcap : ty ECap) (cjalrIntStatus : ty (Option Bool))
                    (pccTag : ty Bool) (pccEcap : ty ECap)
                    (inst : ty Inst)
  : LetExpr ty (Option CfPayload) :=
    LetE pccTagOut : Bool <-
      caseDefault (k := Bool) [
          (Or [ #isBranch ; #isCjal ], #inBounds) ;
          (#isCjalr, #cjalrTag) ]
        #pccTag ;

    LetE cdNum      : Bit RegIdxSz <- getCd inst ;
    LetE cs1Num     : Bit RegIdxSz <- getCs1 inst ;
    LetE isCdZero   : Bool         <- isZero #cdNum ;
    LetE isCs1Cra   : Bool         <- Eq #cs1Num $Cra ;
    LetE isCdCra    : Bool         <- Eq #cdNum $Cra ;
    LetE isReturn   : Bool         <- And [ #isCdZero ; #isCs1Cra ] ;
    LetE isCall     : Bool         <- #isCdCra ;
    LetE isTakenCf   : Bool         <- Or [ And [ #isBranch ; #isCond ] ; #isCjal ; #isCjalr ] ;
    LetE tagChanged  : Bool         <- And [ #isTakenCf ; Not (Eq #pccTagOut #pccTag) ] ;
    LetE ecapChanged : Bool         <- And [ #isCjalr ; Not (Eq #cjalrEcap #pccEcap) ] ;
    LetE capChanged  : Bool         <- Or [ #tagChanged ; #ecapChanged ; #isMret ] ;
    LetE isMiRet      : Bool         <- Eq (#inst`[31:20]) $0x102 ;

    LetE cjalrOp : CjalrOp <- STRUCT {
      "isCall"     ::= #isCall ;
      "isReturn"   ::= #isReturn
    } ;

    LetE addrECap : ControlFlowAddrECap <- STRUCT {
      "interruptStatus" ::= #cjalrIntStatus ;
      "op"              ::= ITE #isCjalr
                                (UNION (ControlFlowAddrECapOpType, "Cjalr" ::= #cjalrOp))
                                (UNION (ControlFlowAddrECapOpType, "Mret" ::= #isMiRet))
    } ;

    LetE cfOpPayload : CfOp <-
      ITE (Or [#isBranch; #isCjal])
        (UNION (CfOpType, "ControlFlowAddrOnly" ::= ITE #isBranch
                                                   (UNION (ControlFlowAddrOnlyOpType, "Branch" ::= #isCond))
                                                   (UNION (ControlFlowAddrOnlyOpType, "Cjal" ::= #isCall))))
        (UNION (CfOpType, "ControlFlowAddrECap" ::= #addrECap)) ;

    LetE newPcc : FullECapWithTag <- STRUCT {
      "tag"  ::= #pccTagOut ;
      "ecap" ::= #cjalrEcap ;
      "addr" ::= #addrIn
    } ;

    LetE cfPayload : CfPayload <- STRUCT {
      "NewPcc"     ::= #newPcc ;
      "capChanged" ::= #capChanged ;
      "CfOp"       ::= #cfOpPayload
    } ;
    LetE isCf : Bool <- Or [ #isBranch ; #isCjal ; #isCjalr ; #isMret ] ;
    @RetE _ (Option CfPayload) (STRUCT { "data" ::= #cfPayload; "valid" ::= #isCf }).

  Definition ScrCsr (isScr isCsr : ty Bool)
                    (scrIdx : ty (Bit ScrIdxSz))
                    (csrIdx : ty (Bit CsrIdxSz))
                    (newTag : ty Bool)
                    (cs1Ecap : ty ECap)
                    (operand : ty Addr)
                    (inst : ty Inst) : LetExpr ty (Option ScrCsrPayload) :=
    LetE isScrCsr : Bool <- Or [ #isScr ; #isCsr ] ;
    LetE isSet    : Bool <- Eq (#inst`[13:12]) $2 ;
    LetE isClear  : Bool <- Eq (#inst`[13:12]) $3 ;
    LetE isWrite  : Bool <- Or [ Eq (#inst`[13:12]) $1 ; isNotZero (getCs1 inst) ] ;
    LetE scrCsrIdx : (TaggedUnion ScrCsrIdx) <-
      ITE #isScr
          (UNION (ScrCsrIdx, "Scr" ::= #scrIdx))
          (UNION (ScrCsrIdx, "Csr" ::= #csrIdx)) ;
    (* MePcc, Mtcc, MiPcc and Mitcc hold instruction addresses, which are always even *)
    LetE scrAddr      : Bit ScrAddrSz <- getScr inst ;
    LetE isSpecialPcc : Bool <-
      And [ #isScr ;
            Or [ Eq #scrAddr $(getScrAddr "MePcc"%string) ;
                 Eq #scrAddr $(getScrAddr "Mtcc"%string) ;
                 Eq #scrAddr $(getScrAddr "MiPcc"%string) ;
                 Eq #scrAddr $(getScrAddr "Mitcc"%string) ] ] ;
    LetE specialAddr  : Addr <-
      ITE #isSpecialPcc {< TruncMsb (AddrSz - 1) 1 #operand, Const ty (Bit 1) Zmod.zero >} #operand ;
    LetE NewSpecialVal : FullECapWithTag <-
      STRUCT { "tag" ::= #newTag; "ecap" ::= #cs1Ecap; "addr" ::= #specialAddr } ;
    LetE scrCsrPayload : ScrCsrPayload <- STRUCT {
      "SpecialDest"  ::= #scrCsrIdx ;
      "SpecialValue" ::= #NewSpecialVal ;
      "isSet"        ::= #isSet ;
      "isClear"      ::= #isClear ;
      "isWrite"      ::= #isWrite
    } ;
    @RetE _ (Option ScrCsrPayload) (STRUCT { "data" ::= #scrCsrPayload; "valid" ::= #isScrCsr }).

End FunctionalUnits.
