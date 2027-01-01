# Cheriot
CHERIoT ISA specification, formal verification, and implementation in [Guru](https://github.com/Cherified/Guru).

The Makefile expects ${BINARY} to point to the binary to run and ${COMPILE_BINARY} to be the command to generate the binary.
It also needs [CHERIoT LLVM](https://github.com/CHERIoT-Platform/llvm-project) in ${LLVM_DIR} so that ${LLVM_DIR}/bin/{llvm-objdump,llvm-objcopy} exist.
Use this [link](https://github.com/CHERIoT-Platform/cheriot-rtos/blob/main/docs/GettingStarted.md#building-cheriot-llvm) to build LLVM.

## Architectural & Specification Differences (`cheriot-sail` vs. Our Specification)

Our ISA specification (and hence the implementation) has the following intentional differences compared to `cheriot-sail`, which came about to optimize or clean up the specification and implementation instead of carrying over legacy RISC-V choices:

1. **Separate Exception and Interrupt Paths**:
   - A synchronous exception sets `MePcc`, `mcause` and `mtval` and jumps to `Mtcc`. It does not change `mie`. `mret` only jumps to `MePcc`.
   - An interrupt is taken when `mie` is set and any of `MEIP`, `MTIP` or `MSIP` is set. It saves the `PCC` in `MiPcc`, clears `mie` and jumps to `Mitcc`; `MePcc`, `mcause` and `mtval` are untouched. There is no interrupt cause register: the handler reads `mip`.
   - Interrupt return, `MiRet`, reuses the `sret` encoding (needs `ASR`): it jumps to `MiPcc`, sets `mie` and clears `MSIP`.
   - Special registers: `Mitcc` (25, resets to the executable root, like `Mtcc`), `MiPcc` (26, resets to null) and `Miscratchc` (27, resets to null), besides `Mtcc` (28), `Mtdc` (29), `Mscratchc` (30) and `MePcc` (31).
   - `mstatus` is replaced by `mie` (`0x304`), which holds only the global interrupt enable, in bit 0; writes keep only that bit. There is no `MPIE` and no per-source enable, and an access to `0x300` is an illegal instruction.
   - Sentries still set or clear `mie` as before.

2. **Deferred Jump Faults**:
   - In `cheriot-sail`, invalid `CJALR` targets/sentries synchronously raise hardware exceptions in the execute stage.
   - In our ISA specification, `CJALR`, `CJAL`, and branches do **not** synchronously fault on invalid targets/sentries. Instead, they clear `PCC.tag` (marking `PCC` invalid). The exception is deferred until the subsequent **Instruction Fetch (IF)** stage.
   - The source of the jump is not recorded: on a deferred jump fault, `MePcc` holds the `PCC` of the faulting *fetch*, and there is no register holding the `PCC` of the jump/branch that produced it.

3. **5-bit `cE` Capability Encoding**:
   - In standard CHERIoT, capability bounds use a compressed exponent E.
   - In our ISA specification (`SpecDefines.v`), `cE` is 5 bits (`ExpSz = 5`), `cT` is 8 bits (`CapcTSz = 8`), `B` is 9 bits (`CapBSz = 9`), and permissions `p` are 6 bits.
   - The property M_msb = (cE != 0) is leveraged such that cE = 0x1F (all ones) represents E = 0 with M_msb = 1, allowing exact 32-bit representation of decompressed bounds.

4. **`ScrSanitizer` Tag Sanitization**:
   - Tag validation on SCR writes checks LSB = 0 for `MePcc`, `Mtcc`, `MiPcc` and `Mitcc`, and `ScrCsr` clears the LSB of the written address for all four. Writing an odd address clears the tag rather than raising an immediate fault or modifying the capability metadata.

5. **Unified `MTVAL` Encoding for All Exceptions**:
   - In our ISA specification, all exceptions, including standard RISC-V exceptions, set `MTVAL` in the same structured format (`{S, RegIdx, Cause}`) that CHERI exceptions use, regardless of whether `MCAUSE` is a CHERI or standard RISC-V cause code.
   - For example:
     - **Illegal Instruction** (`EXC_IllegalInst`): `MTVAL.RegIdx` points to `PCC` (the PC capability where the illegal instruction was fetched).
     - **Misaligned Accesses** (`EXC_LoadAddrMisaligned`, `EXC_StoreAddrMisaligned`): `MTVAL.RegIdx` points to the capability register (`cs1`) performing the dereference.

6. **MMIO Register Decoding & Peripheral Interrupt Semantics**:
   - **Word-Aligned Register Decoding**: For peripherals (`SpecRevoker.v`, `Clint.v`, `Plic.v`), register offset decoding ignores the low 2 bits (`LgNumBytesXlen`), treating accesses within a 4-byte boundary as addressing the corresponding 32-bit register.
   - **Revoker W1C Semantics**: `SpecRevoker.v` implements Write-1-to-Clear (W1C) semantics: writing a word with bit 0 set clears the interrupt, while bit 0 = 0 leaves the status untouched. Writes to unrelated registers do not disturb `interruptStatus`.
   - **Sticky Timer Interrupt**: Timer comparisons (`mtime >= mtimecmp`) in `Clint.v` are unsigned. To prevent dropped interrupts when `mtimecmp` is close to `2^64 - 1` and `mtime` rolls over to 0, `Clint.v` latches the match in `mtip` (and samples it into `sampledMtip`), clearing both only on an MMIO write to `mtimecmp` (`0x4000`) or `mtimecmph` (`0x4004`).

7. **`mip` Has One Writable Bit**:
   - `mip`'s `MEIP` and `MTIP` bits reflect the peripheral interrupt pending registers in `Plic.v` and `Clint.v` and cannot be written.
   - `MSIP` (bit 3) is a stored bit: a CSR write to `mip` (which needs `ASR`) changes only `MSIP`. Interrupt return (`MiRet`) clears it.

8. **`WFI` Is an Illegal Instruction**:
   - There is no wait-for-interrupt state; `WFI` (`SYSTEM` opcode with `funct3 = 0` and `csrAddr = 0x105`) raises `EXC_IllegalInst`.
   - In the CHERIoT RTOS switcher, `ECALL` (`mcause = 11`) is a yield: the exception handler sets `MSIP`, the interrupt handler calls the scheduler (`scheduler::exception_entry`), which expires any elapsed timers (`Timer::expiretimers()`) and switches to the next runnable thread (`Thread::schedule()`), and the exception handler returns past the `ECALL` when the thread resumes.
   - The idle thread loop in `boot.S` is `ecall; j .Lidle_loop`: when all user threads are sleeping, it yields into the scheduler, which polls `mtime` to wake up any threads whose timeout has elapsed.

9. **Revoker's epoch is read-only**:
   - This prevents conflicts if software tries to write the epoch mid-sweep

## TODO

- Support for CAS and other atomics.

## Use of AI

AI was used to generate the proof that the pipelined implementation refines the specification
(`pipelinedMod_refines_spec` in [Proof/RefTop.v](Proof/RefTop.v), and the files it depends on).

<!--
---

## Multi-Core Memory Consistency & Pipeline Refinement Specification

This section defines the formal operational contract for memory ordering (`FENCE`), instruction synchronization (`FENCE.I`), and pipeline refinement for the CHERIoT processor in Coq.

The specification models a multi-core system as an **atomic, 1-step interleaved transition system** on shared memory (`specMemTree`). To allow the hardware implementation to pipeline, buffer, and reorder memory accesses without violating the sequential specification, program traces must satisfy the following contracts.

### 1. The Multi-Core Program Validity Contract (`FENCE`)

#### Definition 1: True Dependency on a Single Core
A later memory access `I2` has a **True Dependency** on an earlier memory access `I1` on the same core if and only if:
* `I1` is a load and varying the value loaded by `I1` (while keeping all other register and memory state unchanged) produces a different **target address** or **store data** for `I2`.

*(Pseudo-dependencies, such as `y = x * 0` or `y = x XOR x`, where the address and data remain constant regardless of `I1`'s loaded value, are NOT true dependencies).*

#### Definition 2: The Multi-Core Precondition Filter Rule
In the atomic specification, for any two distinct memory addresses `A` and `B`:

**Whenever:**
1. Core 1 performs an access `access1(A)` and later performs `Store(B)`.
2. Core 2 performs `Load(B)` (observing Core 1's write to `B`) and later performs `access2(A)`.
3. At least one of `access1(A)` or `access2(A)` is a `Store` (i.e., the accesses to `A` conflict across the two cores).

**The program trace is Valid if and only if:**
* Either there is an appropriate `FENCE` (i.e. `FENCE(R, W)` or `FENCE(W,W)`) in between `access1(A)` and `Store(B)` OR there is a True Dependency from `access1(A)` to `Store(B)`.
* Either there is an appropriate `FENCE` (i.e. `FENCE(R, W)` or `FENCE(R,R)`) in between `Load(B)` and `access2(A)` OR there is a True Dependency from `Load(B)` to `access2(A)`.

---

### 2. The Instruction Synchronization Contract (`FENCE.I`)

#### The Dynamic `FENCE.I` Rule
On any dynamic execution trace executed on the atomic specification:
* Whenever a trace contains a `Store(A)` and later a `Fetch(A)`, there must be a `FENCE.I` in between.

---

### 3. The Refinement Theorem

A ValidProgram is one where all traces generated when executed on the atomic specification satisfy the `FENCE` Rule (Section 1) and the `FENCE.I` Rule (Section 2).

```coq
Theorem pipeline_refines_spec : forall (p : Program) (result : FinalState),
  ValidProgram p -> Pipeline_Exec p result -> Spec_Exec p result.
```
-->
