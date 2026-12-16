-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_first_replay_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:13:23.498976+00:00
-- url     : https://prove2.me/submissions/14e21b0c-cb05-461d-9a4d-72820058fd4d

import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_54.hex_05.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_table_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem firstReplayImported_schedulerCountedDispatch_empty_online : (∀ (pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0),
    let code := rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := finish, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4}) :=
  scheduler_prepass_execution_specifications.2.1

private theorem firstReplayImported_schedulerPrepass_remove_absent : (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0)
    (absent : s.machine.nm (pieceContextAddress s.machine e.u) = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56) :=
  scheduler_prepass_execution_specifications.2.2.2.2.1

private theorem firstReplayImported_schedulerPrepass_erase_online : (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[18] s
    t = {s with machine := t.machine,work := s.work+18} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.1

private theorem firstReplayImported_schedulerPrepass_birth_online : (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 4*s.machine.nr 2+41
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)+(dims.id+dims.u)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.2.1

private theorem firstReplayImported_schedulerReopenFrame_online : (∀ (pre post : OnlineProgram) (replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let code := contextFrameStartCode.map (relocateBranch pre.length) ++ [ArithmeticInstruction.jump replay]
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 8*s.machine.nr 2+21
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.2.2.1

private theorem firstReplayImported_frameCursor_advance : (∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s t : InteractionState}
    (atHeader : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (buffer : readOutput (activeChildState t.machine childPC) = rows)
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1)),
    SchedulerFrameCursor entry childPC bits root floor rows rest t) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.2.2.2.2

private theorem firstReplayImported_frameRemoval_store_directory : (∀ (s : ArithmeticState) (key value index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value (pieceContextAddress s index) =
      s.nm (pieceContextAddress s index)) :=
  scheduler_frame_table_specifications.2.2.2.1

private theorem firstReplayImported_frameRemoval_store_marks : (∀ (s : ArithmeticState) (key value : ℕ) (marks : ℕ → ℕ)
    (same : ∀ index, s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) index) = marks index)
    (index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value
        (frameRemovalAddress (s.nr 2) (s.nr 56) index) = Function.update marks key value index) :=
  scheduler_frame_table_specifications.2.2.2.2.1

private theorem firstReplayImported_frameRemoval_store_output : (∀ {s t : ArithmeticState} (key value pc : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (active : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2),
    readOutput (activeChildState t pc) = readOutput (activeChildState s pc)) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.1

private theorem firstReplayImported_frameRecordCount_positive : (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) :=
  scheduler_frame_normalization_specifications.2.2.2.1

private theorem firstReplayImported_frameScan_init_to_replay : (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    edits.foldl advanceFrameScan ⟨frameRecordCount edits,(fun _ => 0),batches⟩ =
      ⟨0,(fun key => lastRemovalRank key edits),survivingOldBatches edits batches⟩) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem firstReplayImported_frameRecordCount_ge_length : (∀ (edits : List PieceEdit),
    edits.length ≤ frameRecordCount edits) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem firstReplayImported_decodeEdits_frame_at : (∀ {fuel i : ℕ} {rows : Graph} {edit : PieceEdit}
    {rest : List PieceEdit} (decodes : decodeEdits (fuel+1) (rows.drop i) = some (edit::rest)),
    decodeEdits fuel (rows.drop (i+pieceEditRecords edit)) = some rest ∧
      match edit with
      | .remove key => ∃ row, rows[i]? = some row ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, rows[i]? = some row ∧ row.id = 1 ∧
          row.u = key ∧ row.v = edgeId
      | .create key parents edges => ∃ row dims,
          rows[i]? = some row ∧ rows[i+1]? = some dims ∧ row.id = 2 ∧ row.u = key ∧
          dims.id = parents.length ∧ dims.u = edges.length) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.2.2.1

private theorem firstReplayImported_scheduledUnweightedProgram_passes_split : (∀ (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let start := schedulerInitializedPrefix C K d
    let entry := start.length+(schedulerBootCode 0 samplingK 0).length
    let child := entry+schedulerBodyLength decomposer
    let base := child+schedulerBodyLength additive
    let targets := schedulerReturnTargets entry decomposer additive
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    ∃ scan replay publish suffix : OnlineProgram,
      scan.length = loc.prepass ∧ replay.length = loc.replay ∧ publish.length = loc.publish ∧
      P = scan ++ (schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core ++
        (schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core ∧
      P = replay ++ (schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core ∧
      P = publish ++ schedulerPublishCode loc.publish loc.resume regs ++ suffix) :=
  scheduler_linked_program_specifications.1

private theorem firstReplayImported_schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem firstReplayImported_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem firstReplayChecked_scheduler_consume_edit_frame_with {State Acc Edit : Type*} (step : State → State)
    (advance : Acc → Edit → Acc) (invariant : Acc → List Edit → State → Prop)
    (charge : Edit → ℕ)
    (one : ∀ batches edit edits s, invariant batches (edit::edits) s →
      ∃ ticks ≤ charge edit, invariant (advance batches edit) edits (step^[ticks] s))
    (batches : Acc) (edits : List Edit) (s : State)
    (initial : invariant batches edits s) :
    ∃ ticks ≤ (edits.map charge).sum,
      invariant (edits.foldl advance batches) [] (step^[ticks] s) := by
  induction edits generalizing s batches with
  | nil => exact ⟨0,by simp,initial⟩
  | cons edit rest ih =>
    obtain ⟨first,firstCost,started⟩ := one batches edit rest s initial
    obtain ⟨more,moreCost,finished⟩ :=
      ih (batches := advance batches edit) (s := step^[first] s) started
    refine ⟨more+first,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      omega
    · rw [Function.iterate_add_apply]
      exact finished

private theorem contextCell_add (s : ArithmeticState) (i j : ℕ) :
    physicalChildCell s (i+j) = physicalChildCell s i + j*(2*2^s.nr 2) := by
  simp only [physicalChildCell,contextAddress,childDataCell]
  ring

set_option maxHeartbeats 850000 in

private theorem firstReplayChecked_schedulerPrepass_finish_online (pre post : OnlineProgram) (retire replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58 := by
  let base := pre.length
  let parser := rememberRemaining ++ schedulerEditDispatchCode (base+2) (base+86) (base+28) base (base+70)
  let tail : List ArithmeticInstruction := markRemoval (base+28) base retire ++
    skipBirthPayloadCode.map (relocateBranch (base+70)) ++ [ArithmeticInstruction.jump base]
  let restart : List ArithmeticInstruction := contextFrameStartCode.map (relocateBranch (base+86)) ++ [.jump replay]
  let front := pre ++ (parser++tail).map OnlineInstruction.core
  let P := pre ++ (schedulerFramePrepassCode base retire replay).map OnlineInstruction.core ++ post
  let advance := onlineStep P n m 0 T ε G false S ω
  have frontLen : front.length = base+86 := by
    rw [show front.length = base+(parser++tail).length by simp only [front,base,List.length_append,List.length_map]]
    rfl
  have layout : P = front ++ restart.map .core ++ post := by
    simp [P,front,parser,tail,restart,schedulerFramePrepassCode,List.append_assoc,Nat.add_assoc]
  let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
  let q := {s with machine := {s.machine with pc := base+86,nr := regs},work := s.work+4}
  have dispatch : advance^[4] s = q := by
    have run := firstReplayImported_schedulerCountedDispatch_empty_online pre ((tail++restart).map .core++post)
      (base+86) (base+28) base (base+70) n m T ε G S ω s pc live running empty
    have code : pre ++ parser.map .core ++ ((tail++restart).map OnlineInstruction.core++post) = P := by
      rw [layout]; simp [front,List.append_assoc]
    change (onlineStep (pre++parser.map .core++((tail++restart).map OnlineInstruction.core++post)) n m 0 T ε G false S ω)^[4] s = q at run
    rw [code] at run
    exact run
  have next := firstReplayImported_schedulerReopenFrame_online front post replay childPC n m T ε G S ω q frontLen.symm live running
  dsimp only at next
  have qBits : q.machine.nr 2 = s.machine.nr 2 := rfl
  rw [frontLen,qBits] at next
  change ((onlineStep (front++restart.map .core++post) n m 0 T ε G false S ω)^[8*s.machine.nr 2+21] q = _) ∧ _ at next
  rw [← layout] at next
  obtain ⟨changed,arrives,alive,rows,cursor,stride,nat,real,_,keep⟩ := next
  dsimp only
  change let t := advance^[8*s.machine.nr 2+25] s; _
  dsimp only
  have runs : advance^[8*s.machine.nr 2+25] s = advance^[8*s.machine.nr 2+21] q := by
    rw [show 8*s.machine.nr 2+25 = (8*s.machine.nr 2+21)+4 by omega,
      Function.iterate_add_apply advance (8*s.machine.nr 2+21),dispatch]
  rw [runs]
  refine ⟨?_,arrives,alive,rows,cursor,stride,nat,real,
    keep 1 (by decide) (by decide) (by decide),keep 2 (by decide) (by decide) (by decide),
    keep 56 (by decide) (by decide) (by decide),keep 57 (by decide) (by decide) (by decide),
    keep 59 (by decide) (by decide) (by decide),keep 41 (by decide) (by decide) (by decide),
    keep 63 (by decide) (by decide) (by decide),keep 58 (by decide) (by decide) (by decide)⟩
  have time : q.work+(8*s.machine.nr 2+21) = s.work+(8*s.machine.nr 2+25) := by dsimp [q]; omega
  rw [time] at changed
  exact changed

set_option maxHeartbeats 750000 in
private theorem firstReplayChecked_schedulerPrepass_first_edit (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (scan : FrameScanState) (edit : PieceEdit)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows scan (edit::rest) s) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ 8*bits+52,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFirstScan pre.length childPC bits root floor rows (advanceFrameScan scan edit) rest t ∧
      t.history = s.history := by
  let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
  let step := onlineStep P n m 0 T ε G false S ω
  let i := rows.length-frameRecordCount (edit::rest)
  obtain ⟨header,rank,emptyBatches,emptyDir,marks⟩ := ready
  have count : 0 < s.machine.nr 60 := by
    rw [header.count]
    exact (Nat.zero_le _).trans_lt (firstReplayImported_frameRecordCount_positive edit rest)
  have stride : s.machine.nr 12 = 2*2^s.machine.nr 2 := by rw [header.stride,header.width]
  have cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1) := header.cursor
  have headerFields : ∃ fuel, decodeEdits (fuel+1) (rows.drop i) = some (edit::rest) := by
    obtain ⟨fuel,h⟩ := header.decodes
    cases fuel with
    | zero => cases eq : rows.drop i <;> simp [i,decodeEdits,eq] at h
    | succ fuel => exact ⟨fuel,h⟩
  obtain ⟨fuel,encoded⟩ := headerFields
  have fields := (firstReplayImported_decodeEdits_frame_at encoded).2
  have bankRead {t : InteractionState} (nat : t.machine.nm = s.machine.nm) (real : t.machine.rm = s.machine.rm)
      (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
      (offset : t.machine.nr 56 = s.machine.nr 56) : readOutput (activeChildState t.machine childPC) = rows := by
    rw [← header.buffer]
    simp only [readOutput,activeChildState,nat,real,slot,width,offset]
  have finish {t : InteractionState} {ticks : ℕ} (status : t = {s with machine := t.machine,work := s.work+ticks})
      (pc : t.machine.pc = pre.length) (live : t.machine.halted = false)
      (buffer : readOutput (activeChildState t.machine childPC) = rows)
      (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
      (offset : t.machine.nr 56 = s.machine.nr 56) (stepSize : t.machine.nr 12 = s.machine.nr 12)
      (remaining : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
      (atNext : t.machine.nr 28 = physicalChildCell s.machine (3*(i+pieceEditRecords edit)+1))
      (directory : ∀ key, t.machine.nm (pieceContextAddress t.machine key) = 0)
      (table : ∀ key, t.machine.nm (frameRemovalAddress bits floor key) = (advanceFrameScan scan edit).ranks key) :
      SchedulerFirstScan pre.length childPC bits root floor rows (advanceFrameScan scan edit) rest t ∧
      t.history = s.history := by
    have running : t.done = false := (congrArg InteractionState.done status).trans header.running
    have history := congrArg InteractionState.history status
    refine ⟨⟨firstReplayImported_frameCursor_advance header pc live running buffer slot width offset stepSize remaining atNext,
      ?_,?_,directory,table⟩,history⟩
    · have dec : (advanceFrameScan scan edit).remaining = scan.remaining-pieceEditRecords edit := by
        cases edit <;> rfl
      rw [dec,rank,show frameRecordCount (edit::rest) = pieceEditRecords edit+frameRecordCount rest from rfl]
      omega
    · cases edit <;> simp [advanceFrameScan,emptyBatches,advancePieceBatches]
  change ∃ ticks ≤ 8*bits+52, SchedulerFirstScan _ _ _ _ _ _ _ _ (step^[ticks] s) ∧ (step^[ticks] s).history = s.history
  cases edit with
  | remove key =>
    obtain ⟨e,row,tag,rfl⟩ := fields
    obtain ⟨status,pc,live,remaining,next,nat,real,slot,width,stepSize,offset⟩ :=
      firstReplayImported_schedulerPrepass_remove_absent pre post retire replay childPC i n m T ε G S ω s header.pc
        header.live header.running count cursor stride (by rwa [header.buffer]) tag (emptyDir e.u)
    have activeSlot : 0 < s.machine.nr 1 := by rwa [header.slot]
    have slotFits : s.machine.nr 1 < 2^s.machine.nr 2 := by rwa [header.slot,header.width]
    refine ⟨8*s.machine.nr 2+52,by rw [header.width],finish status pc live ?_ slot width offset stepSize
      remaining next ?_ ?_⟩
    · exact (firstReplayImported_frameRemoval_store_output e.u (s.machine.nr 60) childPC nat real slot width offset
        activeSlot slotFits).trans header.buffer
    · intro key
      rw [pieceContextAddress,pieceDirectoryAddress,width,offset,nat]
      exact (firstReplayImported_frameRemoval_store_directory s.machine e.u (s.machine.nr 60) key).trans (emptyDir key)
    · intro key
      have marks' (k : ℕ) : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) k) = scan.ranks k := by
        rw [header.width,header.offset]; exact marks k
      rw [nat,← header.width,← header.offset]
      exact (firstReplayImported_frameRemoval_store_marks s.machine e.u (s.machine.nr 60) scan.ranks marks' key).trans
        (by simp only [advanceFrameScan,rank,header.count])
  | eraseEdge key edgeId =>
    obtain ⟨e,row,tag,_,_⟩ := fields
    obtain ⟨status,pc,live,remaining,next,nat,real,keep⟩ :=
      firstReplayImported_schedulerPrepass_erase_online pre post retire replay childPC i n m T ε G S ω s header.pc
        header.live header.running count cursor stride (by rwa [header.buffer]) tag
    have slot := keep 1 (by decide)
    have width := keep 2 (by decide)
    have offset := keep 56 (by decide)
    refine ⟨18,by omega,finish status pc live (bankRead nat real slot width offset) slot width offset
      (keep 12 (by decide)) remaining next ?_ ?_⟩
    · intro key
      rw [pieceContextAddress,pieceDirectoryAddress,width,offset,nat]
      exact emptyDir key
    · intro key
      rw [nat]
      exact marks key
  | create key parents edges =>
    obtain ⟨e,dims,row,dimensions,tag,_,labels,edgeCount⟩ := fields
    obtain ⟨status,pc,live,remaining,next,nat,real,slot,width,stepSize,offset,_,_,_,_,_⟩ :=
      firstReplayImported_schedulerPrepass_birth_online pre post retire replay childPC i n m T ε G S ω s header.pc
        header.live header.running count cursor stride (by rwa [header.buffer]) tag (by rwa [header.buffer])
    refine ⟨4*s.machine.nr 2+41,by rw [header.width]; omega,
      finish status pc live (bankRead nat real slot width offset) slot width offset stepSize ?_ ?_ ?_ ?_⟩
    · rw [remaining,labels,edgeCount,pieceEditRecords]; omega
    · rw [next,labels,edgeCount,pieceEditRecords]
      rw [show 3*(i+(2+parents.length+edges.length))+1 =
        (3*(i+2)+1)+3*(parents.length+edges.length) by omega,
        contextCell_add s.machine (3*(i+2)+1) (3*(parents.length+edges.length))]
      ring
    · intro key
      rw [pieceContextAddress,pieceDirectoryAddress,width,offset,nat]
      exact emptyDir key
    · intro key
      rw [nat]
      exact marks key


private theorem firstReplayChecked_schedulerPrepass_first_scan (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ edits.length*(8*bits+52),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFirstScan pre.length childPC bits root floor rows ⟨0,(fun key => lastRemovalRank key edits),[]⟩ [] t ∧
        t.history = s.history := by
  let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
  let step := onlineStep P n m 0 T ε G false S ω
  let invariant (scan : FrameScanState) (suffix : List PieceEdit) (q : InteractionState) :=
    SchedulerFirstScan pre.length childPC bits root floor rows scan suffix q ∧ q.history = s.history
  have one (scan : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (q : InteractionState)
      (h : invariant scan (edit::rest) q) : ∃ ticks ≤ 8*bits+52,
      invariant (advanceFrameScan scan edit) rest (step^[ticks] q) := by
    obtain ⟨ticks,cost,next,same⟩ := firstReplayChecked_schedulerPrepass_first_edit pre post retire replay childPC bits root floor
      n m T ε G S ω rows active fits scan edit rest q h.1
    exact ⟨ticks,cost,next,same.trans h.2⟩
  obtain ⟨ticks,cost,scanned⟩ := firstReplayChecked_scheduler_consume_edit_frame_with step advanceFrameScan
    invariant (fun _ => 8*bits+52) one ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s ⟨ready,rfl⟩
  rw [firstReplayImported_frameScan_init_to_replay] at scanned
  have charge : ticks ≤ edits.length*(8*bits+52) := by simpa using cost
  refine ⟨ticks,charge,?_⟩
  simpa only [invariant,survivingOldBatches,List.filter_nil] using scanned


private theorem firstReplayChecked_schedulerPrepass_first_replay (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)
    (decoded : decodeEdits rows.length rows = some edits) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFrameCursor replay childPC bits root floor rows edits t ∧
      t.history = s.history ∧
      (∀ key, t.machine.nm (pieceContextAddress t.machine key) = 0) ∧
      ∀ key, t.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits := by
  let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
  let step := onlineStep P n m 0 T ε G false S ω
  obtain ⟨ticks,cost,⟨header,_,_,directory,marks⟩,same⟩ := firstReplayChecked_schedulerPrepass_first_scan pre post retire replay
    childPC bits root floor n m T ε G S ω rows active fits edits s ready
  let u := step^[ticks] s
  have empty : u.machine.nr 60 = 0 := header.count
  have more := firstReplayChecked_schedulerPrepass_finish_online pre post retire replay childPC n m T ε G S ω u
    header.pc header.live header.running empty
  obtain ⟨state,pc,live,count,cursor,stride,nat,real,slot,width,offset,_,_,_,_,_⟩ := more
  let t := step^[8*u.machine.nr 2+25] u
  have tNat : t.machine.nm = u.machine.nm := nat
  have tReal : t.machine.rm = u.machine.rm := real
  have tSlot : t.machine.nr 1 = u.machine.nr 1 := slot
  have tWidth : t.machine.nr 2 = u.machine.nr 2 := width
  have tOffset : t.machine.nr 56 = u.machine.nr 56 := offset
  let total := (8*u.machine.nr 2+25)+ticks
  have reached : step^[total] s = t := Function.iterate_add_apply step _ _ _
  have size : frameRecordCount edits = rows.length := firstReplayImported_pieceEditRecords_sum_of_decode decoded
  have visits : edits.length ≤ rows.length := (firstReplayImported_frameRecordCount_ge_length edits).trans size.le
  have charge := cost.trans (Nat.mul_le_mul_right (8*bits+52) visits)
  change ∃ z ≤ _, SchedulerFrameCursor replay childPC bits root floor rows edits (step^[z] s) ∧ _
  refine ⟨total,by dsimp only [total]; rw [header.width]; omega,?_⟩
  rw [reached]
  have start : rows.length-frameRecordCount edits = 0 := by rw [size,Nat.sub_self]
  refine ⟨⟨pc,live,(congrArg InteractionState.done state).trans header.running,?_,slot.trans header.slot,
    width.trans header.width,offset.trans header.offset,?_,?_,?_,?_⟩,
    (congrArg InteractionState.history state).trans same,?_,?_⟩
  · rw [← header.buffer]
    change readOutput (activeChildState t.machine childPC) = readOutput (activeChildState u.machine childPC)
    simp only [readOutput,activeChildState,tNat,tReal,tSlot,tWidth,tOffset]
  · exact stride.trans (by rw [header.width])
  · exact count.trans ((congrArg List.length header.buffer).trans size.symm)
  · rw [start,show 3*0+1 = 1 by decide,physicalChildCell,slot,width,offset]
    exact cursor
  · exact ⟨rows.length,by simpa only [start,List.drop_zero] using decoded⟩
  · intro key
    rw [pieceContextAddress,pieceDirectoryAddress,tWidth,tOffset,tNat]
    exact directory key
  · intro key
    rw [tNat]
    exact marks key

private theorem firstReplayChecked_schedulerPrepass_first_routed (pre post : OnlineProgram)
    (retire replay childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)
    (decoded : decodeEdits rows.length rows = some edits) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := routed^[ticks] (s,tapes)
      SchedulerFrameCursor replay childPC bits root floor rows edits t.1 ∧ t.2 = tapes ∧
      (∀ key, t.1.machine.nm (pieceContextAddress t.1.machine key) = 0) ∧
      ∀ key, t.1.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits := by
  let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
  obtain ⟨ticks,cost,cursor,same,directory,marks⟩ := firstReplayChecked_schedulerPrepass_first_replay pre post retire replay
    childPC bits root floor n m T ε G S ω rows active fits edits s ready decoded
  have routed := firstReplayImported_schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω ticks
    (congrArg (fun h : History => h.2.2) same)
  refine ⟨ticks,cost,?_⟩
  dsimp only at routed ⊢
  rw [routed]
  exact ⟨cursor,rfl,directory,marks⟩


private theorem firstReplayChecked_scheduledUnweightedProgram_first_replay_from_state (C K samplingK d n m T slots childPC bits root floor : ℕ)
    (decomposer additive : OnlineProgram) (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (rows : Graph) (edits : List PieceEdit) (active : 0 < root) (fits : root < 2^bits)
    (decoded : decodeEdits rows.length rows = some edits) :
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let base := entry+schedulerBodyLength decomposer+schedulerBodyLength additive
    let loc := schedulerCoordinatorLocations base (schedulerReturnTargets entry decomposer additive) regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    SchedulerFirstScan loc.prepass childPC bits root floor rows ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s →
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := routed^[ticks] (s,tapes)
      SchedulerFrameCursor loc.replay childPC bits root floor rows edits t.1 ∧ t.2 = tapes ∧
      (∀ key, t.1.machine.nm (pieceContextAddress t.1.machine key) = 0) ∧
      ∀ key, t.1.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits := by
  dsimp only
  intro ready
  let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let base := entry+schedulerBodyLength decomposer+schedulerBodyLength additive
  let loc := schedulerCoordinatorLocations base (schedulerReturnTargets entry decomposer additive) regs retire reconcile
  obtain ⟨scan,_,_,_,scanLen,_,_,scanCode,_,_⟩ :=
    firstReplayImported_scheduledUnweightedProgram_passes_split C K samplingK d decomposer additive regs retire reconcile
  rw [scanCode]
  have run := firstReplayChecked_schedulerPrepass_first_routed scan
    ((schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core)
    loc.retire loc.replay childPC bits root floor slots n m T ε G S ω rows active fits edits s tapes
    (by rwa [scanLen]) decoded
  dsimp only at run
  rwa [scanLen] at run

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {State Acc Edit : Type*} (step : State → State)
    (advance : Acc → Edit → Acc) (invariant : Acc → List Edit → State → Prop)
    (charge : Edit → ℕ)
    (one : ∀ batches edit edits s, invariant batches (edit::edits) s →
      ∃ ticks ≤ charge edit, invariant (advance batches edit) edits (step^[ticks] s))
    (batches : Acc) (edits : List Edit) (s : State)
    (initial : invariant batches edits s),
    ∃ ticks ≤ (edits.map charge).sum,
      invariant (edits.foldl advance batches) [] (step^[ticks] s)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (scan : FrameScanState) (edit : PieceEdit)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows scan (edit::rest) s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ 8*bits+52,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFirstScan pre.length childPC bits root floor rows (advanceFrameScan scan edit) rest t ∧
      t.history = s.history) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ edits.length*(8*bits+52),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFirstScan pre.length childPC bits root floor rows ⟨0,(fun key => lastRemovalRank key edits),[]⟩ [] t ∧
        t.history = s.history) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)
    (decoded : decodeEdits rows.length rows = some edits),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFrameCursor replay childPC bits root floor rows edits t ∧
      t.history = s.history ∧
      (∀ key, t.machine.nm (pieceContextAddress t.machine key) = 0) ∧
      ∀ key, t.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits) ∧
  (∀ (pre post : OnlineProgram)
    (retire replay childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)
    (decoded : decodeEdits rows.length rows = some edits),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := routed^[ticks] (s,tapes)
      SchedulerFrameCursor replay childPC bits root floor rows edits t.1 ∧ t.2 = tapes ∧
      (∀ key, t.1.machine.nm (pieceContextAddress t.1.machine key) = 0) ∧
      ∀ key, t.1.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits) ∧
  (∀ (C K samplingK d n m T slots childPC bits root floor : ℕ)
    (decomposer additive : OnlineProgram) (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (rows : Graph) (edits : List PieceEdit) (active : 0 < root) (fits : root < 2^bits)
    (decoded : decodeEdits rows.length rows = some edits),
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let base := entry+schedulerBodyLength decomposer+schedulerBodyLength additive
    let loc := schedulerCoordinatorLocations base (schedulerReturnTargets entry decomposer additive) regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    SchedulerFirstScan loc.prepass childPC bits root floor rows ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s →
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := routed^[ticks] (s,tapes)
      SchedulerFrameCursor loc.replay childPC bits root floor rows edits t.1 ∧ t.2 = tapes ∧
      (∀ key, t.1.machine.nm (pieceContextAddress t.1.machine key) = 0) ∧
      ∀ key, t.1.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits) :=
  ⟨@firstReplayChecked_scheduler_consume_edit_frame_with, @firstReplayChecked_schedulerPrepass_finish_online, @firstReplayChecked_schedulerPrepass_first_edit, @firstReplayChecked_schedulerPrepass_first_scan, @firstReplayChecked_schedulerPrepass_first_replay, @firstReplayChecked_schedulerPrepass_first_routed, @firstReplayChecked_scheduledUnweightedProgram_first_replay_from_state⟩

#print axioms solution
