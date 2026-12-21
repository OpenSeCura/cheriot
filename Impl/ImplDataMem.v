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

From Stdlib Require Import String List ZArith.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics Composition.
From Cheriot Require Import SpecDefines FunctionalUnits ImplCommon ImplDevice SpecFetchDeferred ShiftFifo.

Set Implicit Arguments.
Unset Strict Implicit.
Set Asymmetric Patterns.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope guru_scope.

Definition MemFenceReq : Kind := STRUCT_TYPE {
  "dstIdx" :: Bit RegIdxSzReal ;
  "addr"   :: Addr ;
  "op"     :: MemFenceUnion
}.

Definition DataMemStateList : list (string * Kind) :=
  [ ("LoadRq", Bit 0) ;
    ("LoadRp", LoadCmd) ;
    (* a tagged capability load response, before its revocation check (`checkRevocation`) *)
    ("Check",  RevCmd) ;
    ("RevRq",  RevCmd) ;
    ("RevRp",  RevCmd) ].

Definition DataMemState : Kind := TaggedUnion DataMemStateList.

Section DataMemStages.
  Variable capacity : nat.

  Definition implDataMemTree : Tree Elem :=
    Node "" [
      Node "inputBuf" [ fifoTree capacity MemFenceReq ] ;
      Leaf "state"    (EReg (Build_Reg DataMemState (Some (getDefault _))))
    ].

  Definition pState : RegPath implDataMemTree :=
    Eval cbn in (getChildRegPathTree implDataMemTree "state").

  Definition readState (ty : Kind -> Type) : Action ty implDataMemTree DataMemState :=
    ReadReg "state" pState (fun v => Return #v).

  Definition writeState (ty : Kind -> Type) (val : ty DataMemState) : Action ty implDataMemTree (Bit 0) :=
    WriteReg pState #val Retv.

  Definition np_dmInputFifo : NodePath implDataMemTree :=
    Eval cbn in (getNodePath implDataMemTree ".inputBuf.fifo").

  Definition dataMemIsEmpty (ty : Kind -> Type) : Action ty implDataMemTree Bool :=
    LetA inEmpty : Bool         <- liftAction np_dmInputFifo (@isEmpty capacity MemFenceReq ty) ;
    LetA state   : DataMemState <- @readState ty ;
    Return (And [ #inEmpty ; #state `? "LoadRq" ]).

  Definition dataMemIsFull (ty : Kind -> Type) : Action ty implDataMemTree Bool :=
    liftAction np_dmInputFifo (@isFull capacity MemFenceReq ty).

  Definition dataMemEnq (ty : Kind -> Type)
    (dstIdx : ty (Bit RegIdxSzReal)) (addr : ty Addr) (op : ty MemFenceUnion) :
    Action ty implDataMemTree (Bit 0) :=
    Let req : MemFenceReq <- STRUCT {
      "dstIdx" ::= #dstIdx ;
      "addr"   ::= #addr ;
      "op"     ::= #op
    } ;
    liftAction np_dmInputFifo (@enq capacity MemFenceReq ty req).

  Definition implDataMemIfc (ty : Kind -> Type) : @DataMemIfc ty := {|
    dataMemTree     := implDataMemTree ;
    dataMem_isEmpty := @dataMemIsEmpty ty ;
    dataMem_isFull  := @dataMemIsFull ty ;
    dataMem_enq     := @dataMemEnq ty
  |}.

  Variable pcAddrInit : Z.
  Variable bpTree fetchTree decodeTree mulDivTree : Tree Elem.
  Variable executeIfc : forall ty, @ExecuteIfc ty.
  Variable memIfc : forall ty, @MemIfc ty.
  Variable ty : Kind -> Type.

  Local Abbreviation rfTree := (rfTree pcAddrInit).
  Local Abbreviation memTree := (memIfc ty).(memTree).
  Local Abbreviation executeTree := (executeIfc ty).(executeTree).
  Local Abbreviation coreTree := (coreTree rfTree bpTree memTree fetchTree decodeTree executeTree implDataMemTree mulDivTree).
  Local Abbreviation gprPathsWithKind := (gprPathsWithKind pcAddrInit).

  Definition np_rf : NodePath coreTree :=
    Eval cbn in (getNodePath coreTree "core.rf.").

  Definition np_waitBits : NodePath coreTree :=
    Eval cbn in (getNodePath coreTree "core.waitBits.").

  Definition np_mem : NodePath coreTree :=
    Eval cbv in (embedNodeIntoPath (getNodePath coreTree "core.mem") singletonChildPath).

  Definition np_execute : NodePath coreTree :=
    Eval cbv in (embedNodeIntoPath (getNodePath coreTree "core.execute") singletonChildPath).

  Definition np_dataMem : NodePath coreTree :=
    Eval cbn in (getNodePath coreTree "core.dataMem.").

  Definition np_inputFifo : NodePath coreTree :=
    Eval cbn in (getNodePath coreTree "core.dataMem..inputBuf.fifo").

  Local Definition commitWb (dstIdx : ty (Bit RegIdxSzReal)) (dstVal : ty FullECapWithTag) : Action ty coreTree (Bit 0) :=
    If (isNotZero #dstIdx) Then (
      Let waitFalse : Bool <- ConstBool false ;
      Act (liftAction np_rf (writeRegsList gprPathsWithKind #dstIdx #dstVal)) ;
      liftAction np_waitBits (@writeGprWaitBit ty dstIdx waitFalse)
    ) ;
    Retv.

  (* =========================================================================
   * STAGE 1: loadRqOrStoreOrFence
   *
   * - Active when state is "LoadRq". Dispatches head of inputFifo via
   *   dispatchMemFence:
   *   - Store:  issues mem_writeMem and dequeues inputFifo.
   *   - Load:   issues mem_readMemRq, transitions state to "LoadRp", and
   *             dequeues inputFifo.
   *   - Fence:  issues mem_fenceI_req / mem_fence_req and dequeues
   *             inputFifo.
   * ========================================================================= *)
  Definition loadRqOrStoreOrFence : Action ty coreTree (Bit 0) :=
    LetA state     : DataMemState       <- liftAction np_dataMem (@readState ty) ;
    LetA inputHead : Option MemFenceReq <- liftAction np_inputFifo (@first capacity MemFenceReq ty) ;

    If (And [ #state `? "LoadRq" ; #inputHead`"valid" ]) Then (
      Let  req    : MemFenceReq      <- #inputHead`"data" ;
      Let  dstIdx : Bit RegIdxSzReal <- ##req`"dstIdx" ;
      Let  addr   : Addr             <- ##req`"addr" ;
      Let  op     : MemFenceUnion    <- ##req`"op" ;
      LetL mfAct  : MemFenceAction   <- dispatchMemFence dstIdx addr op ;

      If (##mfAct `? "Mem") Then (
        Let memAct : MemAction <- ##mfAct `! "Mem" ;

        If (##memAct `? "Store") Then (
          Let st        : StoreCmd                  <- ##memAct `! "Store" ;
          Let stAddr    : Addr                      <- ##st`"addr" ;
          Let stVal     : FullCapWithTag            <- ##st`"stVal" ;
          Let memSize   : Bit LgLgNumBytesFullCapSz <- ##st`"memSize" ;
          LetA accepted : Bool                      <- liftAction np_mem ((memIfc ty).(mem_writeMem) stAddr stVal memSize) ;
          If #accepted Then (
            liftAction np_inputFifo (@deq capacity MemFenceReq ty)
          ) ;
          Retv
        ) Else (
          Let  ld        : LoadCmd                   <- ##memAct `! "Load" ;
          Let  ldAddr    : Addr                      <- ##ld`"addr" ;
          Let  pending   : PendingLoad               <- ##ld`"pending" ;
          Let  memSize   : Bit LgLgNumBytesFullCapSz <- ##pending`"memSize" ;
          LetA accepted  : Bool                      <- liftAction np_mem ((memIfc ty).(mem_readMemRq) ldAddr memSize) ;
          If #accepted Then (
            Let nextState : DataMemState <- UNION (DataMemStateList, "LoadRp" ::= #ld) ;
            Act (liftAction np_dataMem (@writeState ty nextState)) ;
            liftAction np_inputFifo (@deq capacity MemFenceReq ty)
          ) ;
          Retv
        ) ;
        Retv
      ) Else (
        Let fenceVal : FenceOp <- ##mfAct `! "Fence" ;
        Let isFenceI : Bool    <- ##fenceVal`"FenceI" ;
        LetIf accepted : Bool <-
          If #isFenceI Then (
            liftAction np_mem ((memIfc ty).(mem_fenceI_req))
          ) Else (
            liftAction np_mem ((memIfc ty).(mem_fence_req) fenceVal)
          ) ;
        If #accepted Then (
          Act (If #isFenceI Then (
            liftAction np_execute (executeIfc ty).(execute_clearFenceIPend)
          ) ; Retv) ;
          liftAction np_inputFifo (@deq capacity MemFenceReq ty)
        ) ;
        Retv
      ) ;
      Retv
    ) ;
    Retv.

  (* A tagged capability load: its revocation check is left to the next cycle *)
  Definition isTaggedCapLoad (pl : ty PendingLoad) (memVal : ty FullCapWithTag) : Expr ty Bool :=
    And [ Eq (##pl`"memSize") ($LgNumBytesFullCapSz : Expr ty (Bit LgLgNumBytesFullCapSz)) ;
          ##memVal`"tag" ;
          ##pl`"isMC" ].

  (* The revocation command of a load response (state Check): the base, the destination and the
   * decoded, attenuated capability, as `dispatchLoadResponse` computes them *)
  Definition loadCheckCmd (pl : ty PendingLoad) (memVal : ty FullCapWithTag) : LetExpr ty RevCmd :=
    LetE dstIdx     : Bit RegIdxSzReal <- ##pl`"dstIdx" ;
    LetE isLM       : Bool             <- ##pl`"isLM" ;
    LetE isLG       : Bool             <- ##pl`"isLG" ;
    LetE isMC       : Bool             <- ##pl`"isMC" ;
    LetE rawTag     : Bool             <- ##memVal`"tag" ;
    LetE capTag     : Bool             <- And [ #rawTag ; #isMC ] ;
    LetE rawCap     : Cap              <- ##memVal`"cap" ;
    LetE rawDataLsb : Addr             <- ##memVal`"addr" ;
    LETE ldECap     : ECap             <- decodeAndAttenuateCap rawCap rawDataLsb capTag isLM isLG ;
    LetE capVal     : FullECapWithTag  <- STRUCT {
      "tag"  ::= #capTag ;
      "ecap" ::= #ldECap ;
      "addr" ::= #rawDataLsb
    } ;
    LetE pr         : PendingRev       <- STRUCT {
      "dstIdx" ::= #dstIdx ;
      "capVal" ::= #capVal
    } ;
    @RetE _ RevCmd (STRUCT {
      "base"       ::= ##ldECap`"base" ;
      "pendingRev" ::= #pr
    }).

  (* =========================================================================
   * STAGE 2a: loadRpAndWriteback
   *
   * - Active when state is "LoadRp". Peeks load response via mem_getMemRp.
   * - Unconditionally dequeues mem_deqMemRp when valid. The next state depends only on the
   *   pending load and the response's tag bit, not on the decoded capability:
   *   - tagged capability: stores the revocation command, state "Check" (`checkRevocation`
   *     decides in the next cycle);
   *   - otherwise: writes back to RF the `Writeback` outcome of `dispatchLoadResponse`,
   *     clears waitBit[dstIdx], and transitions state to "LoadRq".
   * ========================================================================= *)
  Definition loadRpAndWriteback (config : RevConfig) : Action ty coreTree (Bit 0) :=
    LetA state : DataMemState <- liftAction np_dataMem (@readState ty) ;

    If (#state `? "LoadRp") Then (
      Let  ld        : LoadCmd                   <- #state `! "LoadRp" ;
      Let  pl        : PendingLoad               <- ##ld`"pending" ;
      LetA memValOpt : Option FullCapWithTag     <- liftAction np_mem ((memIfc ty).(mem_getMemRp)) ;

      If (##memValOpt`"valid") Then (
        Act (liftAction np_mem ((memIfc ty).(mem_deqMemRp))) ;
        Let  memVal  : FullCapWithTag <- ##memValOpt`"data" ;

        If (isTaggedCapLoad pl memVal) Then (
          LetL revInfo   : RevCmd       <- loadCheckCmd pl memVal ;
          Let  nextState : DataMemState <- UNION (DataMemStateList, "Check" ::= #revInfo) ;
          liftAction np_dataMem (@writeState ty nextState)
        ) Else (
          LetL outcome   : LoadOutcome      <- dispatchLoadResponse config pl memVal ;
          Let  wbInfo    : WbCmd            <- #outcome `! "Writeback" ;
          Let  dstIdxV   : Bit RegIdxSzReal <- ##wbInfo`"dstIdx" ;
          Let  dstValV   : FullECapWithTag  <- ##wbInfo`"dstVal" ;
          Let  nextState : DataMemState     <- UNION (DataMemStateList, "LoadRq" ::= ($0 : Expr ty (Bit 0))) ;
          Act (commitWb dstIdxV dstValV) ;
          liftAction np_dataMem (@writeState ty nextState)
        ) ;
        Retv
      ) ;
      Retv
    ) ;
    Retv.

  (* =========================================================================
   * STAGE 2c: checkRevocation
   *
   * - Active when state is "Check"; reads only dataMem's state. Computes
   *   `needsRevocationCheck` of the stored capability:
   *   - needed: issues mem_readRevBitRq; state "RevRp" if accepted, else "RevRq"
   *     (`issueRevRq` retries);
   *   - not needed: writes back the stored capability (the `Writeback` outcome of
   *     `dispatchLoadResponse`), clears waitBit[dstIdx], state "LoadRq".
   * ========================================================================= *)
  Definition checkRevocation (config : RevConfig) : Action ty coreTree (Bit 0) :=
    LetA state : DataMemState <- liftAction np_dataMem (@readState ty) ;

    If (#state `? "Check") Then (
      Let revInfo : RevCmd           <- #state `! "Check" ;
      Let revBase : Bit (AddrSz + 1) <- ##revInfo`"base" ;
      Let pr      : PendingRev       <- ##revInfo`"pendingRev" ;
      Let capVal  : FullECapWithTag  <- ##pr`"capVal" ;
      Let capECap : ECap             <- ##capVal`"ecap" ;
      Let capTag  : Bool             <- ##capVal`"tag" ;
      If (needsRevocationCheck config capECap capTag) Then (
        LetA accepted  : Bool         <- liftAction np_mem ((memIfc ty).(mem_readRevBitRq) revBase) ;
        Let  nextState : DataMemState <- ITE #accepted (UNION (DataMemStateList, "RevRp" ::= #revInfo))
                                                       (UNION (DataMemStateList, "RevRq" ::= #revInfo)) ;
        liftAction np_dataMem (@writeState ty nextState)
      ) Else (
        Let dstIdxV   : Bit RegIdxSzReal <- ##pr`"dstIdx" ;
        Let nextState : DataMemState     <- UNION (DataMemStateList, "LoadRq" ::= ($0 : Expr ty (Bit 0))) ;
        Act (commitWb dstIdxV capVal) ;
        liftAction np_dataMem (@writeState ty nextState)
      ) ;
      Retv
    ) ;
    Retv.

  (* =========================================================================
   * STAGE 2b: issueRevRq
   *
   * - Active when state is "RevRq". Issues mem_readRevBitRq; when accepted,
   *   transitions state to "RevRp".
   * ========================================================================= *)
  Definition issueRevRq : Action ty coreTree (Bit 0) :=
    LetA state : DataMemState <- liftAction np_dataMem (@readState ty) ;

    If (#state `? "RevRq") Then (
      Let  revInfo  : RevCmd           <- #state `! "RevRq" ;
      Let  revBase  : Bit (AddrSz + 1) <- ##revInfo`"base" ;
      LetA accepted : Bool             <- liftAction np_mem ((memIfc ty).(mem_readRevBitRq) revBase) ;
      If #accepted Then (
        Let nextState : DataMemState <- UNION (DataMemStateList, "RevRp" ::= #revInfo) ;
        liftAction np_dataMem (@writeState ty nextState)
      ) ;
      Retv
    ) ;
    Retv.

  (* =========================================================================
   * STAGE 3: revRpAndWriteBack
   *
   * - Active when state is "RevRp". Consumes revocation bit response via
   *   mem_getDeqRevBitRp, writes back final capability to RF, clears
   *   waitBit[dstIdx], and transitions state to "LoadRq".
   * ========================================================================= *)
  Definition revRpAndWriteBack : Action ty coreTree (Bit 0) :=
    LetA state : DataMemState <- liftAction np_dataMem (@readState ty) ;

    If (#state `? "RevRp") Then (
      Let  revInfo   : RevCmd           <- #state `! "RevRp" ;
      Let  revBase   : Bit (AddrSz + 1) <- ##revInfo`"base" ;
      Let  pr        : PendingRev       <- ##revInfo`"pendingRev" ;
      LetA revBitOpt : Option Bool      <- liftAction np_mem ((memIfc ty).(mem_getDeqRevBitRp) revBase) ;

      If (##revBitOpt`"valid") Then (
        Let  revBit    : Bool             <- ##revBitOpt`"data" ;
        LetL wbInfo    : WbCmd            <- dispatchRevResponse pr revBit ;
        Let  dstIdxV   : Bit RegIdxSzReal <- ##wbInfo`"dstIdx" ;
        Let  dstValV   : FullECapWithTag  <- ##wbInfo`"dstVal" ;
        Let  nextState : DataMemState     <- UNION (DataMemStateList, "LoadRq" ::= ($0 : Expr ty (Bit 0))) ;
        Act (commitWb dstIdxV dstValV) ;
        liftAction np_dataMem (@writeState ty nextState)
      ) ;
      Retv
    ) ;
    Retv.

End DataMemStages.
