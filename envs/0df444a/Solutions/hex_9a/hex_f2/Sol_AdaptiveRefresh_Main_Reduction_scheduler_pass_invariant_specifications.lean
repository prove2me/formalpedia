-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_pass_invariant_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:42:28.914688+00:00
-- url     : https://prove2.me/submissions/3db3cc99-53af-4eba-9c21-e151bb5ecfd2

import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

private theorem passImported_emptyLedger : (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (count : s.nm 0 = 0)
    (bank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.nm (s.nr 56) (s.nr 2) 0 i = 0)
    (next : s.nr 59 = 2) (fits : 2 ≤ 2^s.nr 2),
    Nonempty (SchedulerLiveLedger regs [] s)) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem passImported_recordCount : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem frameScan_init_to_replay : (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    edits.foldl advanceFrameScan ⟨frameRecordCount edits,(fun _ => 0),batches⟩ =
      ⟨0,(fun key => lastRemovalRank key edits),survivingOldBatches edits batches⟩) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem advanceFrameReplay_suffix : (∀ (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch),
    advanceFrameReplay ⟨frameRecordCount (edit::rest), fun key => lastRemovalRank key (edit::rest), batches⟩ edit =
      ⟨frameRecordCount rest, fun key => lastRemovalRank key rest,
        match edit with
        | .remove _ => batches
        | .eraseEdge key _ | .create key _ _ =>
          if wasRemoved rest key then batches else advancePieceBatches batches edit⟩) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.1

private theorem frameReplay_finish : (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    edits.foldl advanceFrameReplay ⟨frameRecordCount edits,fun key => lastRemovalRank key edits,batches⟩ =
      ⟨0,(fun _ => 0),(survivingFrameEdits edits).foldl advancePieceBatches batches⟩) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem survivingFrameEdits_fold : (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    (survivingFrameEdits edits).foldl advancePieceBatches (survivingOldBatches edits batches) =
      edits.foldl advancePieceBatches batches) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem scheduler_consume_amortized_frame {State Acc Edit : Type*} (step : State → State)
    (advance : Acc → Edit → Acc) (invariant : Acc → List Edit → State → Prop)
    (one : ∀ batches edit edits s, invariant batches (edit::edits) s →
      ∃ ticks, invariant (advance batches edit) edits (step^[ticks] s))
    (batches : Acc) (edits : List Edit) (s : State) (initial : invariant batches edits s) :
    ∃ ticks, invariant (edits.foldl advance batches) [] (step^[ticks] s) := by
  induction edits generalizing s batches with
  | nil => exact ⟨0,initial⟩
  | cons edit rest ih =>
    obtain ⟨first,started⟩ := one batches edit rest s initial
    obtain ⟨more,finished⟩ := ih (advance batches edit) (step^[first] s) started
    exact ⟨more+first,by rw [Function.iterate_add_apply]; exact finished⟩

private theorem SchedulerPassInvariant.start_empty_of_bank (regs : List (Bool × ℕ)) (entry childPC bits floor : ℕ)
    (rows : Graph) (edits : List PieceEdit) (s : InteractionState) (emptyOutput : s.machine.nm 0 = 0)
    (emptyBank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.machine.nm floor bits 0 i = 0)
    (unallocated : s.machine.nr 59 = 2)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits) (room : 1 < 2^bits) :
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s) := by
  have size : frameRecordCount edits = rows.length := passImported_recordCount decoded
  obtain ⟨ledger⟩ := passImported_emptyLedger regs s.machine emptyOutput
    (by simpa only [width,offset] using emptyBank) unallocated (by rwa [width])
  refine ⟨⟨⟨pc,live,running,buffer,slot,width,offset,stride,count.trans size.symm,?_,?_⟩,rfl,?_,ledger⟩⟩
  · simpa only [size,Nat.sub_self,Nat.mul_zero,Nat.zero_add] using cursor
  · exact ⟨rows.length,by simpa only [size,Nat.sub_self,List.drop_zero] using decoded⟩
  · intro key
    simpa only [frameRemovalAddress,contextBankView,Nat.add_assoc] using
      emptyBank (8*key+7) (by intro j eq; omega)

private theorem SchedulerPassInvariant.start_empty (regs : List (Bool × ℕ)) (entry childPC bits floor : ℕ)
    (rows : Graph) (edits : List PieceEdit) (s : InteractionState) (empty : SchedulerEmptyLedger s.machine)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits) (room : 1 < 2^bits) :
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s) :=
  SchedulerPassInvariant.start_empty_of_bank regs entry childPC bits floor rows edits s empty.count
    (by simpa only [width,offset] using empty.bank) empty.allocation pc live running buffer slot width offset stride count
    cursor decoded room

private theorem scheduler_normalized_frame {State : Type*} (step : State → State) (machine : State → InteractionState)
    (regs : List (Bool × ℕ)) (prepass replay childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit)
    (batches : List PieceBatch) (start : State)
    (scanExtra : ∀ scan suffix s, SchedulerPassInvariant regs prepass childPC bits root floor rows scan suffix (machine s) → Prop)
    (replayExtra : ∀ scan suffix s, SchedulerPassInvariant regs replay childPC bits root floor rows scan suffix (machine s) → Prop)
    (initial : ∃ ready, scanExtra ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits start ready)
    (scanOne : ∀ scan edit rest s ready,
      scanExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next,
        scanExtra (advanceFrameScan scan edit) rest (step^[ticks] s) next)
    (restart : ∀ ranks survivors s ready,
      scanExtra ⟨0,ranks,survivors⟩ [] s ready →
      ∃ ticks, ∃ next,
        replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits (step^[ticks] s) next)
    (replayOne : ∀ scan edit rest s ready,
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      replayExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next, replayExtra (advanceFrameReplay scan edit) rest (step^[ticks] s) next) :
    ∃ ticks, ∃ ready,
      replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] (step^[ticks] start) ready := by
  obtain ⟨first,scanned⟩ := scheduler_consume_amortized_frame step advanceFrameScan
    (fun scan suffix s => ∃ ready, scanExtra scan suffix s ready)
    (fun scan edit rest s h => by obtain ⟨ready,extra⟩ := h; exact scanOne scan edit rest s ready extra)
    ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits start initial
  rw [frameScan_init_to_replay] at scanned
  obtain ⟨scanned,extra⟩ := scanned
  obtain ⟨restartTicks,replaying,other⟩ := restart _ _ (step^[first] start) scanned extra
  let Inv (scan : FrameScanState) (suffix : List PieceEdit) (s : State) :=
    scan.ranks = (fun key => lastRemovalRank key suffix) ∧ ∃ ready, replayExtra scan suffix s ready
  have one (scan : FrameScanState) (edit : PieceEdit) (suffix : List PieceEdit) (s : State)
      (inv : Inv scan (edit::suffix) s) :
      ∃ ticks, Inv (advanceFrameReplay scan edit) suffix (step^[ticks] s) := by
    obtain ⟨cursor,extra⟩ := inv.2
    obtain ⟨ticks,running,other⟩ := replayOne scan edit suffix s cursor inv.1 extra
    refine ⟨ticks,?_,running,other⟩
    have exactScan :
        scan = ⟨frameRecordCount (edit::suffix), (fun key => lastRemovalRank key (edit::suffix)),scan.batches⟩ := by
      cases scan
      exact congrArg₂ (fun n table => (⟨n,table,_⟩ : FrameScanState)) cursor.remaining inv.1
    rw [exactScan,advanceFrameReplay_suffix]
  obtain ⟨last,finished⟩ := scheduler_consume_amortized_frame step advanceFrameReplay
    Inv one ⟨frameRecordCount edits,(fun key => lastRemovalRank key edits),survivingOldBatches edits batches⟩
    edits (step^[restartTicks] (step^[first] start)) ⟨rfl,replaying,other⟩
  have reached := finished.2
  rw [frameReplay_finish,survivingFrameEdits_fold] at reached
  refine ⟨last+(restartTicks+first),?_⟩
  rw [Function.iterate_add_apply step last,Function.iterate_add_apply step restartTicks]
  exact reached

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

theorem solution :
  (∀ (regs : List (Bool × ℕ)) (entry childPC bits floor : ℕ)
    (rows : Graph) (edits : List PieceEdit) (s : InteractionState) (emptyOutput : s.machine.nm 0 = 0)
    (emptyBank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.machine.nm floor bits 0 i = 0)
    (unallocated : s.machine.nr 59 = 2)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits) (room : 1 < 2^bits),
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)) ∧
  (∀ (regs : List (Bool × ℕ)) (entry childPC bits floor : ℕ)
    (rows : Graph) (edits : List PieceEdit) (s : InteractionState) (empty : SchedulerEmptyLedger s.machine)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits) (room : 1 < 2^bits),
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)) ∧
  (∀ {State : Type*} (step : State → State) (machine : State → InteractionState)
    (regs : List (Bool × ℕ)) (prepass replay childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit)
    (batches : List PieceBatch) (start : State)
    (scanExtra : ∀ scan suffix s, SchedulerPassInvariant regs prepass childPC bits root floor rows scan suffix (machine s) → Prop)
    (replayExtra : ∀ scan suffix s, SchedulerPassInvariant regs replay childPC bits root floor rows scan suffix (machine s) → Prop)
    (initial : ∃ ready, scanExtra ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits start ready)
    (scanOne : ∀ scan edit rest s ready,
      scanExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next,
        scanExtra (advanceFrameScan scan edit) rest (step^[ticks] s) next)
    (restart : ∀ ranks survivors s ready,
      scanExtra ⟨0,ranks,survivors⟩ [] s ready →
      ∃ ticks, ∃ next,
        replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits (step^[ticks] s) next)
    (replayOne : ∀ scan edit rest s ready,
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      replayExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next, replayExtra (advanceFrameReplay scan edit) rest (step^[ticks] s) next),
    ∃ ticks, ∃ ready,
      replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] (step^[ticks] start) ready) :=
  ⟨@SchedulerPassInvariant.start_empty_of_bank, @SchedulerPassInvariant.start_empty, @scheduler_normalized_frame⟩

#print axioms solution
