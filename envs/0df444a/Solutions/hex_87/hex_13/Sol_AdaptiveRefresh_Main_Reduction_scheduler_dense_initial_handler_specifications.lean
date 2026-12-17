-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_dense_initial_handler_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T00:59:10.389156+00:00
-- url     : https://prove2.me/submissions/bf757a0c-88b4-415c-992e-7a697c63bb53

import Theorems.hex_d4.hex_93.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_initial_prefix_specifications
import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_84.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_placement
import Theorems.hex_5e.hex_13.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_routing_specifications
import Theorems.hex_d4.hex_81.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_restore_specifications
import Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
import Theorems.hex_75.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_execution_specifications
import Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_dc.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_coordinator_layout_specifications
import Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private frameAddressSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameStrideSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameCursorFinish from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option linter.defProp false in
private abbrev scheduler_native_activation_specifications := @scheduler_installed_runs_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_first_decomposition_specifications := @scheduler_installed_runs_specifications.2.2

set_option linter.defProp false in
private abbrev schedulerCounter_of_no_draw := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineStep_live_work := @scheduler_native_activation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_first_decomposition := @scheduler_first_decomposition_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_delivery_certificate_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_source_checkpoint_specifications := @scheduler_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev scheduler_replay_invariant_specifications := @scheduler_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinFirstParked_ordinal := @scheduler_delivery_certificate_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinMonitor_advance_counter := @scheduler_delivery_certificate_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinObserve_first_callback := @scheduler_delivery_certificate_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinParkedTape := @scheduler_delivery_certificate_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinSource_firstFrame := @scheduler_source_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev apply_initial_births := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.skip_batches := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayMemory.administrative := @scheduler_replay_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_execute_normalized_frame := @scheduler_replay_frame_batch_specifications.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.forget_authority := @scheduler_sampler_archive_specifications.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.output_rows := @scheduler_sampler_archive_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.transport := @scheduler_sampler_archive_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.count_le := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.rows_bound := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev bernsteinRouted_closed_prefix := @scheduler_quiet_control_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerInitialReplayInput.start := @scheduler_initial_report_routing_specifications.2.2

set_option linter.defProp false in
private abbrev schedulerInitialReport_routed := @scheduler_initial_report_routing_specifications.1

set_option linter.defProp false in
private abbrev schedulerInitialGate_online := @scheduler_initial_restore_specifications.2.2

set_option linter.defProp false in
private abbrev frameRecordCount_ge_length := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev frameScan_init_to_replay := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev advanceFrameReplay_survivors := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev noDraw_of_equal_count := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev RegistersSupported.mono := @scheduler_child_context_specifications.1

set_option linter.defProp false in
private abbrev StoredChild.readOutput := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.same_banks := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_le_withStrength := @scheduler_child_context_specifications.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_support := @scheduler_child_context_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_transfer := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineRun_same_outputs_graph := @scheduler_yield_guard_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

set_option linter.defProp false in
private abbrev PieceBatch.initialSampler_matches := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev initialSamplerEdits_fold := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev initialSamplerEdits_onlyBirths := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev denseBoundary_capacity_lt_two_pow_bits := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev denseBoundary_checkpoints_of_grouped_edits := @piece_batch_specifications.2.2.1

set_option linter.defProp false in
private abbrev denseBoundary_pieceEditRecords_sum_of_decode := @piece_batch_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev initialReplay_onlineStep_control_register := @scheduler_child_context_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev ChildInputArrays.preserve_ranges := @scheduler_child_input_specifications.{0, 0}.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerCallback_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduledUnweightedProgram_passes_split := @scheduler_linked_program_specifications.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_coordinator_blocks := @scheduler_initialized_layout_specifications.1

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_ready := @scheduler_frame_execution_specifications.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_targets_after_entry := @scheduler_program_entry_specifications.2.2.1

set_option linter.defProp false in
private abbrev bernsteinScheduler_coordinator_le_length := @scheduler_program_entry_specifications.2.2.2.2.2.1

private theorem bernsteinOnlineStep_fetch {P Q : OnlineProgram} {n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : (ℕ → ℝ)} {s : InteractionState}
    (fetch : P[s.machine.pc]? = Q[s.machine.pc]?) :
    onlineStep P n m 0 T ε G false S ω s = onlineStep Q n m 0 T ε G false S ω s := by
  classical
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, stopped]
  cases hQ : Q[s.machine.pc]? with
  | none =>
    have hP : P[s.machine.pc]? = none := fetch.trans hQ
    simp [onlineStep, stopped, hP, hQ]
  | some op =>
    have hP : P[s.machine.pc]? = some op := fetch.trans hQ
    cases op <;> simp [onlineStep, stopped, hP, hQ, arithmeticStep, List.getElem?_map]

private theorem bernsteinStopped_at_later
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {i ticks : ℕ} (before : i ≤ ticks)
    (stopped : let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.done = true ∨ q.machine.halted = true) :
    (onlineStep P n m 0 T ε G false S ω)^[ticks] s =
      (onlineStep P n m 0 T ε G false S ω)^[i] s := by
  let step := onlineStep P n m 0 T ε G false S ω
  let q := step^[i] s
  have idle : q.done = true ∨ q.machine.halted = true := stopped
  have fixed : step q = q := by simp [step, onlineStep, idle]
  change step^[ticks] s = q
  rw [show ticks = (ticks-i)+i by omega, Function.iterate_add_apply]
  exact Function.iterate_fixed fixed _

theorem SamplerMatchesPiece.initial {pieces : List PieceBatch}
    (sublist : ∀ b ∈ pieces, b.checkpoint.live.Sublist b.checkpoint.birth) :
    List.Forall₂ SamplerMatchesPiece pieces (pieces.map PieceBatch.initialSampler) := by
  induction pieces with
  | nil => exact .nil
  | cons b rest ih =>
    exact .cons (b.initialSampler_matches (sublist b (by simp)))
      (ih (fun p hp => sublist p (List.mem_cons_of_mem _ hp)))

private theorem checkpoint_advance {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next) :
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next := by
  have one : applyPieceEdits (batches.map PieceBatch.checkpoint) [edit] = some next := by
    simp [applyPieceEdits, h]
  simpa only [List.foldl_cons, List.foldl_nil] using denseBoundary_checkpoints_of_grouped_edits one

private def BernsteinReplayEdits.advance {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit}
    {final : List PieceBatch} (ready : BernsteinReplayEdits scan (edit::rest) final) :
    BernsteinReplayEdits (advanceFrameReplay scan edit) rest final := by
  refine ⟨advancePieceBatches ready.logical edit,?_,?_,ready.finish⟩
  · exact (congrArg (fun previous => advanceFrameReplay previous edit) ready.identity).trans
      (advanceFrameReplay_survivors edit rest ready.logical)
  · have pending := ready.pending
    simp only [applyPieceEdits] at pending
    cases applied : applyPieceEdit (ready.logical.map PieceBatch.checkpoint) edit with
    | none => simp [applied] at pending
    | some next =>
       rw [applied] at pending
       change applyPieceEdits next rest = _ at pending
       rw [checkpoint_advance applied]
       exact pending

private def BernsteinRootBuffers.from_callback
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s t parked : ArithmeticState} {msg : EncodedUpdate}
    (stored : StoredChild regs (atContext t 1) parked)
    (arrays : ChildInputArrays s n m φ G msg)
    (pc : s.nr 54 = schedulerChildEntry entry decomposer parked.pc)
    (floor : t.nr 56 = s.nr 56)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t 1)+j.val) =
      s.nr (childMetadataRegisters[j.val]'j.isLt))
    («protected» : ∀ i < s.nr 56, metadataHead (atContext t 1)+9 ≤ i →
        t.nm i = s.nm i ∧ t.rm i = s.rm i)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext t 1)+9 ≤ s.nr j)
    (separateN : s.nr 17+s.nr 21 ≤ s.nr 19) (separateR : s.nr 18+s.nr 22 ≤ s.nr 20)
    (roomN : s.nr 19+4 ≤ s.nr 56) (roomR : s.nr 20+1 ≤ s.nr 56) :
    BernsteinRootBuffers decomposer entry regs n m φ G t parked where
  buffer := {s with nm := t.nm,rm := t.rm}
  oldMessage := msg
  parked := stored
  input := by
    apply arrays.preserve_ranges
    · intro _ _
      rfl
    · rfl
    · intro j lower upper i base hi
      exact («protected» i hi ((afterMetadata j lower upper).trans base)).1
    · intro j lower upper i base hi
      exact («protected» i hi ((afterMetadata j lower upper).trans base)).2
  nativePC := pc
  naturalBank := rfl
  realBank := rfl
  floor := floor.symm
  descriptor := metadata
  arraysNat := separateN
  arraysReal := separateR
  updateNat := roomN
  updateReal := roomR

@[simp] private theorem checkpoint_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

@[simp] private theorem PieceBatch.initialReplay_checkpoint_key (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  checkpoint_fold_key batch.erasedRev batch.start

theorem PieceBatch.initialReplay_checkpoint_live_sublist (batch : PieceBatch) :
    batch.checkpoint.live.Sublist batch.start.live := by
  rcases batch with ⟨start, ids⟩
  induction ids with
  | nil => exact List.Sublist.refl _
  | cons id ids ih =>
    exact List.filter_sublist.trans ih

set_option linter.defProp false in
private abbrev BernsteinRootBufferFrame.of_arrays := @scheduler_dense_initial_prefix_specifications.1

private theorem schedulerStep_preserves_slot
    {P : OnlineProgram} {n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {q : InteractionState} {op : ArithmeticInstruction}
    (fetch : P[q.machine.pc]? = some (.core op))
    (unchanged : destination (.core op) ≠ some (false,1)) :
    (onlineStep P n m 0 T ε G false S ω q).machine.nr 1 = q.machine.nr 1 := by
  apply initialReplay_onlineStep_control_register P n m 0 T ε G false S ω q 1
  intro actual read
  have same : actual = .core op := Option.some.inj (read.symm.trans fetch)
  simpa only [same] using unchanged

set_option linter.defProp false in
private abbrev schedulerRun_window_preserves_slot := @scheduler_dense_initial_prefix_specifications.2.1
private theorem schedulerOnline_core_above
    {P : OnlineProgram} {base n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {q : InteractionState} {op : ArithmeticInstruction}
    (fetch : P[q.machine.pc]? = some (.core op))
    (inside : base ≤ q.machine.pc)
    (targets : SchedulerTargetsAtLeast (base+1) (.core op))
    (running : q.done = false) (live : q.machine.halted = false)
    (stillLive : (onlineStep P n m 0 T ε G false S ω q).machine.halted = false) :
    base < (onlineStep P n m 0 T ε G false S ω q).machine.pc := by
  cases op <;>
    simp_all [onlineStep,arithmeticStep,SchedulerTargetsAtLeast] <;> split_ifs <;> omega

set_option linter.defProp false in
private abbrev schedulerRun_window_past_entry := @scheduler_dense_initial_prefix_specifications.2.2.1

private theorem schedulerBlock_instruction
    {P pre block post : OnlineProgram} (layout : P = pre++block++post)
    {test : ArithmeticInstruction → Prop}
    (scope : ∀ inst ∈ block, ∃ op : ArithmeticInstruction, inst = .core op ∧ test op)
    {pc : ℕ} (lower : pre.length ≤ pc) (upper : pc < pre.length+block.length) :
    ∃ op : ArithmeticInstruction, P[pc]? = some (.core op) ∧ test op := by
  have inside : pc-pre.length < block.length := by omega
  obtain ⟨op,instruction,unchanged⟩ := scope _ (List.getElem_mem (l := block) inside)
  refine ⟨op,?_,unchanged⟩
  rw [layout,List.append_assoc,List.getElem?_append_right lower,List.getElem?_append_left inside,
    List.getElem?_eq_getElem inside,instruction]

private theorem schedulerBlock_slot_instruction
    {P pre block post : OnlineProgram} (layout : P = pre++block++post)
    (scope : ∀ inst ∈ block, ∃ op : ArithmeticInstruction,
      inst = .core op ∧ destination (.core op) ≠ some (false,1))
    {pc : ℕ} (lower : pre.length ≤ pc) (upper : pc < pre.length+block.length) :
    ∃ op : ArithmeticInstruction, P[pc]? = some (.core op) ∧ destination (.core op) ≠ some (false,1) :=
  schedulerBlock_instruction layout scope lower upper

set_option linter.defProp false in
private abbrev schedulerResumeDispatch_window_slot := @scheduler_dense_initial_prefix_specifications.2.2.2.2.1

private theorem relocateBranch_keeps_destination (base : ℕ) (op : ArithmeticInstruction) :
    destination (.core (relocateBranch base op)) = destination (.core op) := by
  cases op <;> rfl

private theorem contextAddress_keeps_slot (op : ArithmeticInstruction) (member : op ∈ contextAddressCode) :
    destination (.core op) ≠ some (false,1) := by
  simp only [contextAddressCode,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem park_keeps_slot (base : ℕ) (regs : List (Bool × ℕ)) :
    ∀ op ∈ schedulerParkCode base regs, destination (.core op) ≠ some (false,1) := by
  have saved : ∀ pc : ℕ, ∀ op ∈ saveChildRegistersCode pc regs,
      destination (.core op) ≠ some (false,1) := by
    induction regs with
    | nil => simp [saveChildRegistersCode]
    | cons reg rest ih =>
      intro pc op member
      obtain ⟨isReal,r⟩ := reg
      simp only [saveChildRegistersCode,List.mem_append] at member
      rcases member with current | later
      · obtain ⟨raw,found,rfl⟩ := List.mem_map.mp current
        rw [relocateBranch_keeps_destination]
        rw [registerStoreCode,List.mem_append] at found
        rcases found with beforeMemory | memory
        · cases isReal <;>
            simp only [registerStorePrelude,Bool.false_eq_true,if_false,if_true,
              List.mem_cons,List.not_mem_nil,or_false] at beforeMemory <;>
            rcases beforeMemory with rfl|rfl|rfl|rfl <;> simp [destination,writtenRegister]
        · obtain ⟨mem,member,rfl⟩ := List.mem_map.mp memory
          rw [relocateBranch_keeps_destination]
          rw [contextMemoryCode,List.mem_append] at member
          rcases member with address | access
          · exact contextAddress_keeps_slot _ address
          · obtain rfl := List.mem_singleton.mp access
            cases isReal <;> decide
      · exact ih _ _ later
  intro op member
  rcases List.mem_append.mp member with bank | descriptor
  · exact saved _ _ bank
  · obtain ⟨raw,found,rfl⟩ := List.mem_map.mp descriptor
    rw [relocateBranch_keeps_destination]
    rw [metadataCode,List.mem_append] at found
    rcases found with address | transfer
    · simp only [metadataAddressCode,List.mem_cons,List.not_mem_nil,or_false] at address
      rcases address with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [metadataTransfers,List.mem_flatMap] at transfer
      obtain ⟨r,_,ins⟩ := transfer
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at ins
      rcases ins with rfl | rfl <;> simp [destination,writtenRegister]

set_option linter.defProp false in
private abbrev schedulerDecompositionCallback_keeps_slot := @scheduler_dense_initial_prefix_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinFirstReport_normalize := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinFirstReplay_start := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinFirstReplay_valid := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_geometry := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_cursor_admin := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_cursor_birth := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_cursor_erase := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.2.2.2

private theorem initialSamplerEdits_creates (batches : List PieceBatch) :
    ∀ edit ∈ initialSamplerEdits batches, edit.creates = true := by
  intro edit member
  obtain ⟨batch,_,rfl⟩ := List.mem_map.mp member
  rfl

set_option linter.defProp false in
private abbrev initialSamplerEdits_records_le := @scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.1

private theorem bernsteinExecuteFrame_certified {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (first : Bool) (origin : ArithmeticState)
    (scanBlock : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (retireBlock : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (replayBlock : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory first limit origin s.machine)
    (allocationBudget : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
    (Keep : InteractionState → (Fin (slots+1) → BucketTape) → Prop)
    (keepInitially : Keep s tapes)
    (keepAdmin : ∀ q unread ticks, Keep q unread → 3*q.machine.nm 0 < 8*2^bits →
      let r := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      r.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine r.machine →
      (∀ i < ticks, coordinator ≤ ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc) → Keep r unread)
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (observeInitially : Observe s ready.pieces tapes)
    (observeAdmin : ∀ q unread ticks {before after : List PieceBatch}
      (old : SchedulerLiveLedger regs before q.machine),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerLiveLedger regs after t.machine,
      Observe q old unread → 3*q.machine.nm 0 < 8*2^bits →
      q.machine.nr 2 = bits → q.machine.nr 56 = floor → q.machine.nr 57 = 8*2^bits →
      t.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine t.machine →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread)
    (Account : ∀ (records work : ℕ) {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → Prop)
    (accountInitially : Account 0 0 ready.pieces)
    (accountAdmin : ∀ records work available {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r),
      records ≤ available → SchedulerAdministrativeFrame q r →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Account records work old → Account available work next)
    (arenaFloor : floor = 32*2^bits) (packedBound : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activate : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      edit ∈ edits →
      BernsteinReplayEdits scan (edit::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory first limit origin q.machine →
      Keep q unread →
      Observe q state.pieces unread →
      q.machine.nr 59+(edit::rest).countP PieceEdit.creates ≤ limit →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∀ records spent, records+pieceEditRecords edit ≤ frameRecordCount edits → Account records spent state.pieces →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan edit) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory first limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+(if edit.creates then 1 else 0) ∧
          (first = true → ticks ≤ activationRate*pieceEditRecords edit) ∧ Keep advanced.1 advanced.2 ∧
          Account (records+pieceEditRecords edit) (spent+ticks) next.pieces ∧
          Observe advanced.1 next.pieces advanced.2) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory first limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        ∃ administrative active, t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (first = true → active ≤ activationRate*frameRecordCount edits) ∧
          Account (frameRecordCount edits) active finished.pieces ∧ Observe t.1 finished.pieces t.2 := by
  let final := edits.foldl advancePieceBatches batches
  let scanRate := 20*bits+96
  let rowRate := 8*bits+75
  let replayRate := 8*bits+62
  let restartCost := 8*bits+25
  let debt := ready.pieces.retirementRows edits
  let scanLimit := scanRate*edits.length+rowRate*debt+restartCost
  have outputBelow {scan : FrameScanState} {suffix : List PieceEdit} {q : InteractionState}
      {unread : Fin (slots+1) → BucketTape} {pc : ℕ}
      (st : SchedulerPassInvariant regs pc childPC bits 1 floor rows scan suffix q)
      (archived : BernsteinSamplerArchive strength maxBirth slots B η st.pieces unread authority)
      (mem : BernsteinReplayMemory first limit origin q.machine) : 3*q.machine.nm 0 < 8*2^bits := by
    have rowBound := st.pieces.rows_bound limit maxBirth mem.allocation.2 archived.forget_authority.output_rows
    have size := st.pieces.ledger.count_le limit maxBirth rowBound
    omega
  let Scan (scan : FrameScanState) (suffix : List PieceEdit) (q : InteractionState)
      (unread : Fin (slots+1) → BucketTape)
      (st : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan suffix q) :=
    BernsteinSamplerArchive strength maxBirth slots B η st.pieces unread authority ∧
      BernsteinReplayMemory first limit origin q.machine ∧ q.machine.nr 59 = s.machine.nr 59 ∧ Keep q unread ∧
      Account 0 0 st.pieces ∧ Observe q st.pieces unread
  let Replay (scan : FrameScanState) (suffix : List PieceEdit) (q : InteractionState)
      (unread : Fin (slots+1) → BucketTape)
      (st : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan suffix q) :=
    Nonempty (BernsteinReplayEdits scan suffix final) ∧
      BernsteinSamplerArchive strength maxBirth slots B η st.pieces unread authority ∧
      BernsteinReplayMemory first limit origin q.machine ∧
      q.machine.nr 59+suffix.countP PieceEdit.creates ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
      ∃ administrative active, q.work = s.work+administrative+active ∧
        administrative ≤ scanLimit+replayRate*(edits.length-suffix.length) ∧ suffix.length ≤ edits.length ∧
        (first = true → active ≤ activationRate*(frameRecordCount edits-frameRecordCount suffix)) ∧
        frameRecordCount suffix ≤ frameRecordCount edits ∧ Keep q unread ∧
        Account (frameRecordCount edits-frameRecordCount suffix) active st.pieces ∧ Observe q st.pieces unread
  have scanAdvance : ∀ scan edit rest q unread ticks st,
      Scan scan (edit::rest) q unread st →
      ticks ≤ (match edit with
        | .remove key =>
          let ctx := st.pieces.slot key
          8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(st.pieces.nodes ctx).length*(8*bits+75))
        | _ => 4*bits+41) →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan scan edit) rest t,
        t.history.2.2 = q.history.2.2 →
        SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = st.pieces.paused →
        (∀ key, (match edit with | .remove other => key ≠ other | _ => True) → next.pieces.slot key = st.pieces.slot key) →
        (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
          coordinator ≤ pc ∧ pc ∉ «protected») →
        Scan (advanceFrameScan scan edit) rest t unread next := by
    intro scan edit rest q unread ticks st prior cost t next noDraw frame paused slotsKept window
    have survives (b : PieceBatch) (member : b ∈ (advanceFrameScan scan edit).batches) :
        b ∈ scan.batches ∧ next.pieces.slot b.start.key = st.pieces.slot b.start.key ∧
          next.pieces.paused b.start.key = st.pieces.paused b.start.key := by
      cases edit with
      | remove key =>
        have previous : b ∈ scan.batches ∧ b.start.key ≠ key := by
          simpa [advanceFrameScan,advancePieceBatches] using member
        exact ⟨previous.1,slotsKept b.start.key previous.2,congrFun paused b.start.key⟩
      | eraseEdge key id => exact ⟨member,slotsKept b.start.key trivial,congrFun paused b.start.key⟩
      | create key parents edges => exact ⟨member,slotsKept b.start.key trivial,congrFun paused b.start.key⟩
    refine ⟨prior.1.transport (fun b hb => (survives b hb).1)
        (fun b hb => (survives b hb).2.1) (fun b hb => (survives b hb).2.2) rfl,
      prior.2.1.administrative frame,frame.allocation.trans prior.2.2.1,
      keepAdmin q unread ticks prior.2.2.2.1 (outputBelow st prior.1 prior.2.1) noDraw frame
        (fun i hi => (window i hi).1),
      accountAdmin 0 0 0 st.pieces next.pieces le_rfl frame survives prior.2.2.2.2.1,
      observeAdmin q unread ticks st.pieces next.pieces prior.2.2.2.2.2
        (outputBelow st prior.1 prior.2.1) st.cursor.width st.cursor.offset
        (arenaRegisters q unread prior.2.2.2.1).1 noDraw frame survives window⟩
  -- At restart, the prepass has filtered exactly the old lifetimes
  -- with a removal in this frame. No other branch needs that fact.
  let FilteredScan (scan : FrameScanState) (suffix : List PieceEdit) (q : InteractionState)
      (unread : Fin (slots+1) → BucketTape)
      (st : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan suffix q) :=
    Scan scan suffix q unread st ∧ ∃ seen, edits = seen++suffix ∧
      scan = seen.foldl advanceFrameScan ⟨frameRecordCount edits,fun _ => 0,batches⟩ ∧
      s.work ≤ q.work ∧ q.work+rowRate*st.pieces.retirementRows suffix ≤
        s.work+scanRate*seen.length+rowRate*debt
  obtain ⟨ticks,finished,extra,outputs,graph⟩ :=
    scheduler_execute_normalized_frame P scanPre scanPost replayPre replayPost retirePre retirePost
      gate erase birth childPC bits floor slots n m T regs ε G S ω rows edits batches s tapes
      scanBlock retireBlock replayBlock coordinator scanAbove retireAbove replayAbove «protected» protection
      rootFits decoded ready FilteredScan Replay
      ⟨⟨archive,memory,rfl,keepInitially,accountInitially,observeInitially⟩,[],rfl,rfl,le_rfl,by simp [debt]⟩
      (by
        intro scan edit rest q unread st prior
        obtain ⟨_,_,_,_,_,_,_,kept,_,_⟩ := prior.2.2.2.2
        exact (bernsteinReplay_geometry st prior.2.1.forget_authority prior.2.2.1 arenaFloor
          (arenaRegisters q unread kept).1 packedBound).1)
      (by
        intro scan edit rest q unread st prior
        obtain ⟨_,_,_,_,_,_,_,kept,_,_⟩ := prior.2.2.2.2
        exact (bernsteinReplay_geometry st prior.2.1.forget_authority prior.2.2.1 arenaFloor
          (arenaRegisters q unread kept).1 packedBound).2.2)
      (by
        intro scan key rest q unread st prior
        have registers := arenaRegisters q unread prior.1.2.2.2.1
        have geometry := bernsteinReplay_geometry st prior.1.1.forget_authority prior.1.2.1 arenaFloor registers.1 packedBound
        exact ⟨registers.2,geometry.1,geometry.2.1⟩)
      (by
        intro scan edit rest q unread ticks st prior cost t next noDraw work frame paused slotsKept retired window
        obtain ⟨seen,remaining,exactScan,priorWork,used⟩ := prior.2
        let removed := match edit with
          | .remove key => if st.pieces.slot key = 0 then 0 else (st.pieces.nodes (st.pieces.slot key)).length
          | _ => 0
        have charged : ticks ≤ scanRate+rowRate*removed := by
          cases edit with
          | remove key =>
            change ticks ≤ 8*bits+52+(if st.pieces.slot key = 0 then 0 else
              12*bits+44+(st.pieces.nodes (st.pieces.slot key)).length*(8*bits+75)) at cost
            by_cases empty : st.pieces.slot key = 0 <;> simp [removed,scanRate,rowRate,empty,Nat.mul_comm] at cost ⊢ <;> omega
          | eraseEdge _ _ | create _ _ _ =>
            change ticks ≤ 4*bits+41 at cost
            simp [removed,scanRate]
            omega
        have recorded : st.pieces.retirementRows (edit::rest) = next.pieces.retirementRows rest+removed := by
          cases edit <;> exact retired
        refine ⟨scanAdvance scan edit rest q unread ticks st prior.1 cost next noDraw frame paused slotsKept window,
          seen++[edit],?_,?_,by rw [work]; omega,?_⟩
        · simpa only [List.append_assoc,List.singleton_append] using remaining
        · rw [List.foldl_append,List.foldl_cons,List.foldl_nil,← exactScan]
        · rw [recorded,Nat.mul_add] at used
          rw [work,List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one]
          omega)
      (by
        intro ranks survivors q unread st prior t next noDraw work frame paused slotsKept window
        obtain ⟨seen,remaining,exactScan,priorWork,used⟩ := prior.2
        rw [List.append_nil] at remaining
        rw [← remaining,frameScan_init_to_replay] at exactScan
        have rankEqual := congrArg FrameScanState.ranks exactScan
        have listEqual := congrArg FrameScanState.batches exactScan
        change ranks = (fun key => lastRemovalRank key edits) at rankEqual
        change survivors = survivingOldBatches edits batches at listEqual
        exact ⟨⟨⟨batches,by rw [rankEqual,listEqual],valid,rfl⟩⟩,
          prior.1.1.transport (fun _ hb => hb) (fun b _ => congrFun slotsKept b.start.key)
            (fun b _ => congrFun paused b.start.key) rfl,prior.1.2.1.administrative frame,
          by rw [frame.allocation,prior.1.2.2.1],
          t.work-s.work,0,by rw [work]; dsimp [restartCost]; omega,
          by
            rw [work]
            simp only [List.length_nil,Nat.sub_zero,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
            dsimp [scanLimit,restartCost]
            rw [← remaining] at used
            omega,
          le_rfl,fun _ => Nat.zero_le _,le_rfl,
          keepAdmin q unread (8*bits+25) prior.1.2.2.2.1 (outputBelow st prior.1.1 prior.1.2.1) noDraw frame
            (fun i hi => (window i hi).1),
          (by
            simpa using (accountAdmin 0 0 0 st.pieces next.pieces le_rfl frame
              (fun b hb => ⟨hb,congrFun slotsKept b.start.key,congrFun paused b.start.key⟩) prior.1.2.2.2.2.1)),
          observeAdmin q unread (8*bits+25) st.pieces next.pieces prior.1.2.2.2.2.2
            (outputBelow st prior.1.1 prior.1.2.1) st.cursor.width st.cursor.offset
            (arenaRegisters q unread prior.1.2.2.2.1).1 noDraw frame
            (fun b hb => ⟨hb,congrFun slotsKept b.start.key,congrFun paused b.start.key⟩) window⟩)
      (by
        intro scan edit rest q unread ticks st prior ranks skip cost t next noDraw work frame paused slotsKept window
        obtain ⟨logical⟩ := prior.1
        obtain ⟨admin,active,total,budget,horizon,birthCharge,records,kept,account,observed⟩ := prior.2.2.2.2
        have allocation := prior.2.2.2.1
        have keptSlots : t.machine.nr 59+rest.countP PieceEdit.creates ≤ s.machine.nr 59+edits.countP PieceEdit.creates := by
          rw [frame.allocation]
          cases edit <;> simp [List.countP_cons,PieceEdit.creates] at allocation <;> omega
        have fewer : frameRecordCount rest ≤ frameRecordCount (edit::rest) := by
          simp [frameRecordCount]
        have sameBatches := BernsteinReplayEdits.skip_batches ranks (by cases edit <;> exact skip)
        have previous (b : PieceBatch) (hb : b ∈ (advanceFrameReplay scan edit).batches) : b ∈ scan.batches := by
          simpa only [sameBatches] using hb
        refine ⟨⟨logical.advance⟩,
          prior.2.1.transport previous
            (fun b _ => congrFun slotsKept b.start.key) (fun b _ => congrFun paused b.start.key) rfl,
          prior.2.2.1.administrative frame,keptSlots,admin+ticks,active,
          by rw [work,total]; omega,?_,by simp at horizon; omega,
          fun first => (birthCharge first).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left fewer _)),
          fewer.trans records,keepAdmin q unread ticks kept (outputBelow st prior.2.1 prior.2.2.1) noDraw frame
            (fun i hi => (window i hi).1),
          accountAdmin _ _ _ st.pieces next.pieces (Nat.sub_le_sub_left fewer _) frame
            (fun b hb => ⟨previous b hb,congrFun slotsKept b.start.key,congrFun paused b.start.key⟩) account,
          observeAdmin q unread ticks st.pieces next.pieces observed
            (outputBelow st prior.2.1 prior.2.2.1) st.cursor.width st.cursor.offset
            (arenaRegisters q unread kept).1 noDraw frame
            (fun b hb => ⟨previous b hb,congrFun slotsKept b.start.key,congrFun paused b.start.key⟩) window⟩
        have stepCount : edits.length-rest.length = (edits.length-(edit::rest).length)+1 := by
          simp only [List.length_cons] at horizon ⊢
          omega
        rw [stepCount,Nat.mul_add,Nat.mul_one]
        simp only [List.length_cons] at budget ⊢
        dsimp [replayRate] at cost ⊢
        dsimp [replayRate] at budget
        omega)
      (by
        intro advance routed scan edit rest q unread st prior member ranks live
        obtain ⟨logical⟩ := prior.1
        obtain ⟨admin,active,total,budget,horizon,birthCharge,records,kept,account,observed⟩ := prior.2.2.2.2
        have credit := prior.2.2.2.1
        have remaining := records
        change pieceEditRecords edit+frameRecordCount rest ≤ frameRecordCount edits at remaining
        have recordFit : frameRecordCount edits-frameRecordCount (edit::rest)+pieceEditRecords edit ≤
            frameRecordCount edits := by
          change frameRecordCount edits-(pieceEditRecords edit+frameRecordCount rest)+pieceEditRecords edit ≤ _
          omega
        obtain ⟨ticks,next,archived,mem,outputs,graph,work,allocated,started,newKeep,newAccount,newObservation⟩ :=
          activate scan edit rest q unread st member logical prior.2.1 prior.2.2.1 kept observed
            (credit.trans allocationBudget) live _ _ recordFit account
        have keptSlots : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59+
            rest.countP PieceEdit.creates ≤ s.machine.nr 59+edits.countP PieceEdit.creates := by
          rw [allocated]
          simpa [List.countP_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using credit
        have tailLength : rest.length ≤ (edit::rest).length := by simp
        have left : rest.length ≤ edits.length := tailLength.trans horizon
        have bound := budget.trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left replayRate (Nat.sub_le_sub_left tailLength _)) scanLimit)
        have recordsLeft : frameRecordCount rest ≤ frameRecordCount edits :=
          (by simp [frameRecordCount] : frameRecordCount rest ≤ frameRecordCount (edit::rest)).trans records
        have restCount : frameRecordCount edits-frameRecordCount (edit::rest)+pieceEditRecords edit =
            frameRecordCount edits-frameRecordCount rest := by
          simp only [frameRecordCount,List.map_cons,List.sum_cons] at records ⊢
          omega
        refine ⟨ticks,next,⟨⟨logical.advance⟩,archived,mem,keptSlots,admin,active+ticks,
          by
            change ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.work =
              s.work+admin+(active+ticks)
            rw [work,total]
            omega,
          bound,left,?_,recordsLeft,newKeep,by rwa [restCount] at newAccount,
          newObservation⟩,outputs,graph⟩
        intro first
        have cost := Nat.add_le_add (birthCharge first) (started first)
        rwa [← Nat.mul_add,restCount] at cost)
  obtain ⟨admin,active,work,budget,_,birthCharge,_,kept,account,observed⟩ := extra.2.2.2.2
  refine ⟨ticks,finished,extra.2.1,extra.2.2.1,outputs,graph,
    by simpa only [bernsteinRoutedStep,List.countP_nil,Nat.add_zero] using extra.2.2.2.1,
    kept,admin,active,work,?_,?_,by simpa only [bernsteinRoutedStep,frameRecordCount,List.map_nil,
      List.sum_nil,Nat.sub_zero] using account,observed⟩
  have finalRate : scanRate+replayRate = 28*bits+158 := by unfold scanRate replayRate; omega
  · simpa only [List.length_nil,Nat.sub_zero,scanLimit,← finalRate,Nat.add_mul,rowRate,debt,restartCost,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using budget
  · intro started
    simpa [frameRecordCount] using birthCharge started

private theorem bernsteinFirstFrame_prepare {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length prepass)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length prepass).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor) (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (visible : readOutput (activeChildState s.machine childPC) = frame.H)
    (source : ValidDecompositionTrace C φ n m [] (frame::later))
    (space : frame.H.length+4 ≤ 2^bits) (limitPos : 2 ≤ limit)
    (reserved : limit ≤ 2^bits-2-frame.H.length)
    (firstTag : s.machine.nr 63 = 0) :
    ∃ callbackTicks normalizeTicks pieces,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*frame.H.length+1)+((8*bits+54)*frame.H.length+2)+
        7+((8*bits+60)*frame.H.length+2)+7 ∧
      let step := bernsteinRoutedStep slots P n m T ε G S
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      let report := readOutput (activeChildState t.1.machine childPC)
      let edits := initialSamplerEdits pieces
      let samplers := edits.foldl advancePieceBatches []
      let original := pieces.map PieceBatch.checkpoint
      ∃ ready : SchedulerPassInvariant regs prepass childPC bits 1 floor report
          ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits t.1,
        StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
        BernsteinReplayMemory true limit origin.machine t.1.machine ∧
        BernsteinSamplerArchive strength maxBirth slots B η ready.pieces t.2 authority ∧
        decodeEdits report.length report = some edits ∧
        applyPieceEdits [] edits = some (samplers.map PieceBatch.checkpoint) ∧
        ValidDecomposition C φ n m frame.G original ∧ ValidDecompositionTrace C φ n m original later ∧
        List.Forall₂ SamplerMatchesPiece pieces samplers ∧ t.1.machine.nr 63 = 1 ∧
        t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
        t.2 = tapes ∧ (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
        origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
        (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
          s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
          origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
        frameRecordCount edits ≤ frame.H.length ∧
        origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = frame.H.length ∧
        (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
        t.1.machine.nr 61 = 2*2^bits ∧
        t.1.machine.nr 59 = 2 ∧
        (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
          normalizePre.length ≤ v.machine.pc ∧
          v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length prepass).length) ∧
        t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
        (∀ forbidden,
          (forbidden < callbackPre.length ∨
            callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
          (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
          ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
          v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
          (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
            callbackPre.length < prepass → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62 := by
  obtain ⟨edits,pieces,decoded,applied,decomposition,tail⟩ := source
  have equality := denseBoundary_checkpoints_of_grouped_edits (batches := []) applied
  rw [← equality] at decomposition tail
  let grouped := edits.foldl advancePieceBatches []
  have unique : (grouped.map fun b => b.start.key).Nodup := by
    simpa only [List.map_map,Function.comp_def,PieceBatch.initialReplay_checkpoint_key] using decomposition.2.1
  have matched : List.Forall₂ SamplerMatchesPiece grouped ((initialSamplerEdits grouped).foldl advancePieceBatches []) := by
    rw [initialSamplerEdits_fold]
    exact SamplerMatchesPiece.initial (fun b hb =>
      (decomposition.2.2.2.2 _ (List.mem_map_of_mem hb)).2.2.2.2.2.2.1)
  obtain ⟨callbackTicks,norm,callbackCost,normalizeCost,rootStored,report,saved,status,sameTape,tag,fresh,unchanged,
    originFloor,originMeta,descriptor,«protected»,rawHeader,control,strideRoot,window,tolerance,quietCallback,strengthKept⟩ :=
    bernsteinFirstReport_normalize P callbackPre callbackPost gatePre gatePost normalizePre normalizePost regs
      prepass childPC bits floor slots n m T ε G frame.H S ω s tapes edits pieces
      callback gate normalizer pc live running slot width offset supported metadata metadataPositive empty
      visible decoded applied space firstTag
  obtain ⟨ready,bank,archive⟩ := bernsteinFirstReplay_start (slots := slots) (strength := strength)
    (maxBirth := maxBirth) (B := B) (η := η) (authority := authority) report saved limitPos reserved fresh
  have records : frameRecordCount edits = frame.H.length := denseBoundary_pieceEditRecords_sum_of_decode decoded
  have editCount : edits.length ≤ frame.H.length := by
    rw [← records]
    exact frameRecordCount_ge_length edits
  have weighted (xs : List PieceEdit) :
      (xs.map fun e => (8*bits+60)*pieceEditRecords e).sum = (8*bits+60)*frameRecordCount xs := by
    induction xs with
    | nil => simp [frameRecordCount]
    | cons e rest ih =>
      change (8*bits+60)*pieceEditRecords e+(rest.map fun f => (8*bits+60)*pieceEditRecords f).sum =
        (8*bits+60)*(pieceEditRecords e+frameRecordCount rest)
      rw [ih,Nat.mul_add]
  have sumWork : (edits.map fun e => (8*bits+60)*pieceEditRecords e).sum = (8*bits+60)*frame.H.length := by
    rw [weighted,records]
  have normalizerCost : norm ≤ 4*bits+24+7*(3*frame.H.length+1)+
      ((8*bits+54)*frame.H.length+2)+7+((8*bits+60)*frame.H.length+2)+7 := by
    apply normalizeCost.trans
    rw [sumWork]
    gcongr
  have samplerRecords := initialSamplerEdits_records_le edits []
  change frameRecordCount (initialSamplerEdits grouped) ≤ 0+frameRecordCount edits at samplerRecords
  rw [Nat.zero_add,records] at samplerRecords
  exact ⟨callbackTicks,norm,grouped,callbackCost,normalizerCost,ready,rootStored,bank,archive,report.report,
    bernsteinFirstReplay_valid grouped unique,
    decomposition,tail,matched,tag,status,sameTape,unchanged,originFloor,originMeta,descriptor,«protected»,
    samplerRecords,rawHeader,
    control,strideRoot,report.unallocated,window,tolerance,quietCallback,strengthKept⟩

private theorem bernsteinInitialized_firstReplay {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (rootSlot : 1 ≤ slots) (positive : 0 < n) (dense : n < m) (capacity : G.length ≤ m)
    (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy (tapes ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)) :
    bernsteinInitialized_firstReplaySpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy ω tapes rootSlot positive dense capacity unit limitPos configuredStrength success arena := by
  unfold bernsteinInitialized_firstReplaySpec
  let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
  let step := bernsteinRoutedStep slots P n m T ε G S
  let child := configurableAdditiveProgram 2000 2001
  let regs := schedulerRegisters decomposer child
  let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let callback := entry+schedulerBodyLength decomposer+schedulerBodyLength child
  let loc := schedulerCoordinatorLocations callback (schedulerReturnTargets entry decomposer child)
    regs schedulerRetireHandler schedulerReconcileHandler
  let bits := (d+1)*capacityBits m
  let floor := 32*2^bits
  let root : Fin (slots+1) := ⟨1,by omega⟩
  let φ := schedulerConductance K m
  let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
  let boot := (5*capacityBits m+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)
  have yields : ∃ k, 0 < (interaction decomposer n m 0 T φ G false strategy (tapes root) k).outputs.length := by
    obtain ⟨k,_,first,rest,outputs,_⟩ := success
    refine ⟨k,?_⟩
    rw [outputs]
    simp
  obtain ⟨nativeTicks,ticks,elapsed,_,frame,atCallback,graph,outputs,work,visible,published,_,_,_,running,live,
    slot,width,offset,metadataReg,view,nativePC,sourceRunning,sourceLive,sourceYield,empty,streams,inputs,geometry,bufferEnd,beforeTag,rootWindow,logStride,tolerance,rootOnly,rootCounter,beforeCallback,logBase,strengthAtCallback⟩ :=
    bernsteinInitializedScheduler_first_decomposition C K samplingK d n m T slots decomposer
      ε G S strategy tapes rootSlot positive dense capacity unit yields
  let q := step^[ticks+boot] (({G := G} : InteractionState),tapes)
  let v := interaction decomposer n m 0 T φ G false strategy (tapes root) nativeTicks
  let parked := pausedYield decomposer n m 0 T φ G false (tapes root) v
  change activeChildState q.1.machine (v.machine.pc+1) = parked.machine at view
  change q.1.machine.nr 1 = 1 at slot
  change q.1.machine.nr 2 = bits at width
  change q.1.machine.nr 56 = floor at offset
  change q.1.machine.nr 57 = 8*2^bits at metadataReg
  change q.1.machine.nr 54 = schedulerChildEntry entry decomposer (v.machine.pc+1) at nativePC
  change DecomposerInputLayout (18*2^bits) G.length q.1.machine at geometry
  change ChildInputArrays q.1.machine n m φ G ([],[]) at inputs
  change q.1.machine.nr 58 = 18*2^bits+childInputCells n G.length at bufferEnd
  change q.1.machine.nr 41 = 8*2^bits at logStride
  change q.1.machine.rm (q.1.machine.nr 57) = schedulerAccuracy C φ ε at tolerance
  change q.1.machine.pc = callback at atCallback
  change q.1.outputs = [] at outputs
  change q.1.G = G at graph
  change q.1.work = boot+ticks at work
  change ticks ≤ nativeTicks*(4*bits+18)+2 at elapsed
  change q.2 = Function.update tapes root (fun i => tapes root (v.history.2.2.length+i)) at streams
  change q.1.machine.nr 63 = 0 at beforeTag
  change q.1.machine.nr 38 = ledgerLogAddress bits floor 0 at logBase
  change q.1.machine.rr 62 = (10000*(samplingK*(capacityBits m)^2) : ℕ) at strengthAtCallback
  change v.done = false at sourceRunning
  change v.machine.halted = false at sourceLive
  change decomposer[v.machine.pc]? = some .yield at sourceYield
  change parked.outputs = [frame] at published
  change frame.H = readOutput (activeChildState q.1.machine v.machine.pc) at visible
  have kept : parked.machine = {v.machine with pc := v.machine.pc+1} := by
    simp [parked,pausedYield,onlineStep,sourceRunning,sourceLive,sourceYield,deliver_empty_message]
  obtain ⟨finish,later,finalOutputs,certified,nativeStartup,records,terminal⟩ := bernsteinSource_firstFrame success
    sourceRunning sourceLive sourceYield published
  have support : RegistersSupported regs (activeChildState q.1.machine (v.machine.pc+1)) := by
    rw [view]
    rw [kept]
    have native : RegistersSupported (switchRegisters decomposer child) v.machine :=
      switchRegisters_support decomposer child decomposer (Or.inl rfl) n m 0 T φ G false strategy (tapes root) nativeTicks
    have wide : RegistersSupported regs v.machine :=
      native.mono (fun r member => by
        simp [regs,schedulerRegisters,switchRegisters_le_withStrength _ _ _ member])
    exact ⟨wide.natural,wide.real⟩
  have positiveMeta : 0 < metadataHead q.1.machine := by
    rw [metadataHead,metadataReg,slot]
    positivity
  have metadata : metadataHead q.1.machine+9 ≤ floor := by
    rw [metadataHead,metadataReg,slot]
    have cap : 0 < 2^bits := by positivity
    dsimp [floor]
    omega
  have rawSpace : limit+frame.H.length+2 ≤ 2^bits := arena frame.H.length records
  have reportRoom : frame.H.length+4 ≤ 2^bits := by omega
  have replayRoom : limit ≤ 2^bits-2-frame.H.length := by omega
  have reportVisible : readOutput (activeChildState q.1.machine (v.machine.pc+1)) = frame.H := by
    change readOutput (activeChildState q.1.machine v.machine.pc) = frame.H
    exact visible.symm
  obtain ⟨⟨callbackPre,callbackPost,callbackLength,callbackBlock⟩,_,_,_,_,_,_,_,_⟩ :=
    bernsteinInitializedScheduler_coordinator_blocks C K samplingK d decomposer
  obtain ⟨⟨gatePre,gatePost,gateLength,gateBlock⟩,_,⟨normPre,normPost,normLength,normBlock⟩,_⟩ :=
    scheduler_initial_report_placement C K samplingK d decomposer
  obtain ⟨cb,norm,pieces,callbackCost,normalizeCost,ready,rootHeld,bank,archive,reportValid,editsValid,decomp,trace,related,tag,status,
    unread,unchanged,originFloor,originMeta,descriptor,«protected»,recordCount,rawHeader,controls,strideRoot,unallocated,normWindow,keptTolerance,quietCallback,strengthKept⟩ :=
    bernsteinFirstFrame_prepare (authority := authority) P callbackPre callbackPost gatePre gatePost normPre normPost regs loc.prepass
      (v.machine.pc+1) bits floor slots limit n m T strength maxBirth ε C φ η B G S ω q.1 q.2 frame later
      (by rwa [callbackLength,gateLength]) (by rwa [normLength]) (by rwa [normLength])
      (by rwa [callbackLength]) live running slot width offset support metadata positiveMeta empty
      reportVisible certified reportRoom limitPos replayRoom beforeTag
  let origin := (step^[cb+2] q).1.machine
  change StoredChild regs (atContext origin 1) (activeChildState q.1.machine (v.machine.pc+1)) at rootHeld
  have rootStored : StoredChild regs (atContext origin 1) parked.machine := view ▸ rootHeld
  have parkedPC : parked.machine.pc = v.machine.pc+1 := by rw [kept]
  have nativeVisible := pausedYield_visible_frame (ω := tapes root) (b := 0) (T := T) (n := n) (m := m)
    (ε := φ) (G := G) (dec := false) sourceRunning sourceLive sourceYield
  have parkedTape : parked.history.2.2.length = v.history.2.2.length := congrArg List.length nativeVisible.2.2.2.2
  change origin.nr 56 = q.1.machine.nr 56 at originFloor
  change origin.nr 57 = q.1.machine.nr 57 at originMeta
  have originAddress : metadataHead (atContext origin 1) = 8*2^bits+9 := by
    simp [metadataHead,atContext,originMeta,metadataReg]
  have afterMetadata (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 20) :
      metadataHead (atContext origin 1)+9 ≤ q.1.machine.nr j := by
    have wide : 3 ≤ 2^bits := by omega
    rw [originAddress]
    interval_cases j <;> first
      | rw [geometry.initialNat]; omega
      | rw [geometry.initialReal]; omega
      | rw [geometry.updateNat]; omega
      | rw [geometry.updateReal]; omega
  have rootRoom : q.1.machine.nr 19+4 ≤ q.1.machine.nr 56 := by
    have big : m < 2^bits := (denseBoundary_capacity_lt_two_pow_bits m).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega)))
    rw [geometry.updateNat,offset]
    dsimp [floor]
    omega
  let rootBuffers : BernsteinRootBuffers decomposer entry regs n m φ G origin parked.machine :=
    BernsteinRootBuffers.from_callback (s := q.1.machine) rootStored inputs (by rwa [parkedPC])
      originFloor descriptor «protected» afterMetadata
      (by rw [geometry.initialNat,geometry.lengthNat,geometry.updateNat])
      (by rw [geometry.initialReal,geometry.lengthReal,geometry.updateReal]; omega)
      rootRoom (by rw [geometry.updateReal,← geometry.updateNat]; omega)
  have rooted : BernsteinRootBufferFrame rootBuffers.buffer origin
      ((step^[norm+(cb+2)]) q).1.machine := by
    apply BernsteinRootBufferFrame.of_arrays
      (ready.cursor.offset.trans (originFloor.trans offset).symm)
      ((controls 57 (by decide)).trans originMeta.symm)
    rintro i (⟨_,below⟩ | ⟨j,lower,upper,_,below⟩)
    · apply unchanged
      have qAddress : metadataHead q.1.machine = 8*2^bits+9 := by
        simp only [metadataHead,metadataReg,slot,Nat.mul_one]
      have address := originAddress.trans qAddress.symm
      rw [address] at below
      exact below.trans_le metadata
    · apply unchanged
      have reserved := rootBuffers.input.reserved j lower upper
      rw [rootBuffers.floor,originFloor,offset] at reserved
      exact below.trans_le reserved
  have buffersAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ rootBuffers.buffer.nr j := by
    intro j lower upper
    change 18*2^bits ≤ q.1.machine.nr j
    interval_cases j <;>
      simp only [geometry.initialNat,geometry.initialReal,geometry.updateNat,geometry.updateReal] <;> omega
  have reservation :
      BernsteinRootReservation rootBuffers.buffer (((step^[norm+(cb+2)]) q).1.machine.nr 58) := by
    have emptyN : q.1.machine.nr 23 = 0 := inputs.updateN.length_eq
    have emptyR : q.1.machine.nr 24 = 0 := inputs.updateR.length_eq
    refine ⟨?_,by change q.1.machine.nr 23 ≤ 4; omega,by change q.1.machine.nr 24 ≤ 1; omega⟩
    intro j lower upper
    change bernsteinRootInputEnd q.1.machine j ≤ _
    rw [(controls 58 (by decide)).trans bufferEnd]
    interval_cases j <;>
      simp [bernsteinRootInputEnd,geometry.initialNat,geometry.initialReal,geometry.updateNat,
        geometry.updateReal,geometry.lengthNat,geometry.lengthReal,childInputCells] <;> omega
  have already : v.outputs = [] := by
    have count := congrArg List.length (published.symm.trans nativeVisible.1)
    change ([frame] : List Snapshot).length = (v.outputs++[_]).length at count
    simp only [List.length_singleton,List.length_append] at count
    exact List.length_eq_zero_iff.mp (by omega)
  have snapshot : frame = ⟨v.G,readOutput v.machine,v.work+1⟩ := by
    have output := published.symm.trans nativeVisible.1
    rwa [already,List.nil_append,List.singleton_inj] at output
  have firstGraph : frame.G = G := by
    rw [snapshot]
    exact onlineRun_same_outputs_graph (P := decomposer) (n := n) (m := m) (b := 0) (T := T)
      (ε := φ) (G := G) (dec := false) (S := strategy) (ω := tapes root)
      ({G := G} : InteractionState) nativeTicks already
  have parkedGraph : parked.G = G :=
    (nativeVisible.2.1.trans (congrArg Snapshot.G snapshot).symm).trans firstGraph
  have nativeInitial : (nativeTicks : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 := by
    have frameWork : frame.work = v.work+1 := congrArg Snapshot.work snapshot
    have nativeWork := onlineStep_live_work decomposer n m 0 T φ G false strategy (tapes root)
      ({G := G} : InteractionState) nativeTicks sourceRunning sourceLive
    have clock : v.work = nativeTicks := by simpa [v,interaction] using nativeWork
    apply le_trans _ nativeStartup
    rw [frameWork,clock]
    exact_mod_cast Nat.le_succ nativeTicks
  refine ⟨norm+(cb+2)+(ticks+boot),v.machine.pc+1,nativeTicks,pieces,frame,origin,parked,norm,?_⟩
  dsimp only
  rw [Function.iterate_add_apply step (norm+(cb+2)) (ticks+boot)]
  refine ⟨ready,rootStored,bank,archive,?_,?_,tag,⟨⟨nativeTicks,⟨sourceRunning,sourceLive,sourceYield⟩,rfl⟩,rfl⟩,
    firstGraph,parkedGraph,decomp,⟨BernsteinSourceContinuation.first published finalOutputs trace terminal⟩,
    reportValid,editsValid,related,⟨rootBuffers,rooted,buffersAbove,reservation⟩,unchanged,?_,published,?_,normalizeCost,recordCount,nativeInitial,records,
    rawHeader,⟨ready.cursor.offset,(controls 57 (by decide)).trans metadataReg,(controls 41 (by decide)).trans logStride,tag⟩,
    strideRoot,(controls 58 (by decide)).trans bufferEnd,keptTolerance.trans tolerance,unallocated,?_,?_,?_⟩
  · exact (congrArg InteractionState.outputs status).trans outputs
  · exact (congrArg InteractionState.G status).trans graph
  · change (step^[norm+(cb+2)] q).2 = q.2 at unread
    change (step^[norm+(cb+2)] q).2 =
      Function.update tapes root (fun i => tapes root (parked.history.2.2.length+i))
    rw [unread,streams,parkedTape]
  · have finalWork : (step^[norm+(cb+2)] q).1.work = q.1.work+(norm+(cb+2)) := by
      have equal := congrArg InteractionState.work status
      exact equal
    let upper := (4*bits+18)*nativeTicks+2
    have nativeBound : ticks ≤ upper := by simpa only [upper,Nat.mul_comm] using elapsed
    calc
      (step^[norm+(cb+2)] q).1.work = boot+ticks+(norm+(cb+2)) := by rw [finalWork,work]
      _ ≤ boot+upper+(norm+(cb+2)) := Nat.add_le_add_right (Nat.add_le_add_left nativeBound _) _
      _ = _ := by rw [callbackCost]; dsimp only [boot,upper]; ring
  · let pieceEntry := entry+schedulerBodyLength decomposer
    have beforeCallback : pieceEntry < callbackPre.length := by
      rw [callbackLength]
      dsimp [callback,pieceEntry,schedulerBodyLength]
      omega
    have callbackBeforeGate : callback ≤ gate := by
      exact bernsteinScheduler_coordinator_le_length C K samplingK d decomposer
    have beforeGate : pieceEntry < gatePre.length := by
      rw [gateLength]
      exact (beforeCallback.trans_le (callbackLength.trans_le callbackBeforeGate))
    intro waypoint pastRoot beforeNormalize i before
    by_cases inRoot : i < ticks+boot
    · have pastEntry : entry ≤ waypoint := by
        have afterEntry : entry ≤ schedulerChildEntry entry decomposer decomposer.length := by
          simp [schedulerChildEntry]
        exact afterEntry.trans pastRoot
      exact rootOnly waypoint pastEntry pastRoot i inRoot
    have split : i = i-(ticks+boot)+(ticks+boot) := by omega
    rw [split,Function.iterate_add_apply]
    by_cases inCallback : i-(ticks+boot) < cb+2
    · obtain ⟨_,_,slotKept,_⟩ := quietCallback pieceEntry (Or.inl beforeCallback) (Or.inl beforeGate) _ inCallback
      change (step^[i-(ticks+boot)] q).1.machine.nr 1 = q.1.machine.nr 1 at slotKept
      intro _
      exact (slotKept.trans slot).le

    let j := i-(ticks+boot)-(cb+2)
    have inNorm : j < norm := by dsimp [j]; omega
    have join : i-(ticks+boot) = j+(cb+2) := by dsimp [j]; omega
    rw [join]
    let code := schedulerInitialReportCode normPre.length loc.prepass
    have layout : P = normPre++code.map .core++normPost := by
      dsimp only [code]
      rwa [normLength]
    let w := (step^[j+(cb+2)] q).1
    have window : normPre.length ≤ w.machine.pc ∧ w.machine.pc < normPre.length+code.length :=
      normWindow j inNorm
    obtain ⟨lo,hi⟩ := window
    have index : w.machine.pc-normPre.length < code.length := by omega
    have fetch : P[w.machine.pc]? = some (.core code[w.machine.pc-normPre.length]) := by
      rw [layout,List.append_assoc,List.getElem?_append_right lo,List.getElem?_append_left (by simpa using index),
        List.getElem?_map,List.getElem?_eq_getElem index]
      rfl
    intro event
    rcases event with atEntry | drew
    · have separation : waypoint < normPre.length := by
        rw [normLength]
        exact beforeNormalize
      change w.machine.pc = waypoint at atEntry
      exact (Nat.not_lt_of_ge (atEntry ▸ lo) separation).elim
    · change w ∈ schedulerDrawStates P at drew
      simp [schedulerDrawStates,fetch] at drew

  · let startTime := ticks+boot
    let elapsed := norm+(cb+2)-1
    have clock : elapsed+(startTime+1) = norm+(cb+2)+startTime := by
      dsimp [elapsed]
      omega
    have rootEnd : schedulerChildEntry entry decomposer decomposer.length ≤ callback := by
      simp [callback,schedulerChildEntry,schedulerBodyLength]
      omega
    have cbEnd : callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length = loc.dispatch := by
      rw [callbackLength,schedulerCallback_size callback gatePre.length regs] <;> rfl
    have childBeyond : loc.dispatch ≤ loc.child := by dsimp [loc,schedulerCoordinatorLocations]; omega
    have resumeBeyond : loc.child ≤ loc.resume := by dsimp [loc,schedulerCoordinatorLocations]; omega
    have dispatchBeyond : callback < loc.dispatch := by
      change callback < callback+(schedulerDecompositionCallback 0 0 regs).length
      have nonempty : 0 < (schedulerDecompositionCallback 0 0 regs).length := by
        simp [schedulerDecompositionCallback] <;> omega
      omega
    have beforePass : loc.resume < loc.prepass := by
      have nonemptyDispatch : 0 < (resumeDispatchCode loc.resume (schedulerReturnTargets entry decomposer child)).length := by
        cases schedulerReturnTargets entry decomposer child <;> simp [resumeDispatchCode]
      change loc.resume < loc.resume+(resumeDispatchCode loc.resume (schedulerReturnTargets entry decomposer child)).length
      omega
    have resumeBeforeGate : loc.resume < gate := by
      obtain ⟨prefixCode,_,_,_,len,_,_,program,_,_⟩ :=
        scheduledUnweightedProgram_passes_split C K samplingK d decomposer child regs
          schedulerRetireHandler schedulerReconcileHandler
      change prefixCode.length = loc.prepass at len
      change bernsteinSchedulerProgram C K samplingK d decomposer true = _ at program
      have prepassWithin : loc.prepass ≤ gate := by
        dsimp only [gate]
        rw [program,List.length_append,List.length_append,len]
        omega
      exact beforePass.trans_le prepassWithin
    have childGuard : (loc.child < callbackPre.length ∨
        callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ loc.child) ∧
        (loc.child < gatePre.length ∨ gatePre.length+2 ≤ loc.child) := by
      exact ⟨Or.inr (cbEnd ▸ childBeyond),Or.inl (by rw [gateLength]; omega)⟩
    have resumeGuard : (loc.resume < callbackPre.length ∨
        callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ loc.resume) ∧
        (loc.resume < gatePre.length ∨ gatePre.length+2 ≤ loc.resume) := by
      exact ⟨Or.inr (by rw [cbEnd]; omega),Or.inl (by rw [gateLength]; omega)⟩
    have early (i : ℕ) (hi : i < startTime) :
        ((step^[i]) (({G := G} : InteractionState),tapes)).1 ∉ schedulerPauseEvent callback loc.child := by
      have range : (step^[i] (({G := G} : InteractionState),tapes)).1.machine.pc <
          schedulerChildEntry entry decomposer decomposer.length := beforeCallback i hi
      intro event
      change (step^[i] (({G := G} : InteractionState),tapes)).1.machine.pc = callback ∨
        (step^[i] (({G := G} : InteractionState),tapes)).1.machine.pc = loc.child at event
      omega
    have noEvents (i : ℕ) (hi : i < elapsed) :
        let j := i+1
        let z := (step^[j] q).1
        z.machine.pc ≠ callback ∧ z.machine.pc ≠ loc.child ∧ z.machine.pc ≠ loc.resume := by
      let j := i+1
      by_cases admin : j < cb+2
      · obtain ⟨childAway,_,_,strict⟩ := quietCallback loc.child childGuard.1 childGuard.2 j admin
        obtain ⟨resumeAway,_,_,_⟩ := quietCallback loc.resume resumeGuard.1 resumeGuard.2 j admin
        have afterCallback : callbackPre.length < gatePre.length := by rw [callbackLength,gateLength]; omega
        have afterNormalize : callbackPre.length < normPre.length := by rw [callbackLength,normLength]; omega
        have afterReplay : callbackPre.length < loc.prepass := by
          rw [callbackLength]
          exact dispatchBeyond.trans_le (childBeyond.trans (resumeBeyond.trans beforePass.le))
        exact ⟨ne_of_gt (by simpa only [callbackLength] using strict afterCallback afterNormalize afterReplay (by dsimp [j]; omega)),
          childAway,resumeAway⟩
      · let k := j-(cb+2)
        have within : k < norm := by dsimp [elapsed,j,k] at *; omega
        have split : j = k+(cb+2) := by dsimp [k]; omega
        have range : normPre.length ≤ (step^[k+(cb+2)] q).1.machine.pc := (normWindow k within).1
        change normPre.length = gate+4 at normLength
        rw [← split,normLength] at range
        have callbackBeforeGate : callback ≤ gate := bernsteinScheduler_coordinator_le_length C K samplingK d decomposer
        have gateBeforeState : gate < (step^[j] q).1.machine.pc :=
          (show gate < gate+4 by omega).trans_le range
        change (step^[j] q).1.machine.pc ≠ callback ∧
          (step^[j] q).1.machine.pc ≠ loc.child ∧ (step^[j] q).1.machine.pc ≠ loc.resume
        exact ⟨ne_of_gt (callbackBeforeGate.trans_lt gateBeforeState),
          ne_of_gt ((resumeBeyond.trans_lt resumeBeforeGate).trans gateBeforeState),
          ne_of_gt (resumeBeforeGate.trans gateBeforeState)⟩
    have shifted (i : ℕ) :
        step^[i] (step^[startTime+1] (({G := G} : InteractionState),tapes)) = step^[i+1] q := by
      rw [show startTime+1 = 1+startTime by omega,Function.iterate_add_apply step 1 startTime,
        ← Function.iterate_add_apply step i 1]
    have nextQuiet : (step^[norm+(cb+2)] q).1.history.2.2 = q.1.history.2.2 := by
      have history := congrArg (fun w : InteractionState => w.history.2.2) status
      exact history
    have rawRun := bernsteinRouted_closed_prefix P slots n m T ε G S ω q.1 q.2
      (norm+(cb+2)) nextQuiet (norm+(cb+2)) le_rfl
    have rawHistory : ((onlineStep P n m 0 T ε G false S ω)^[norm+(cb+2)] q.1).history.2.2 = q.1.history.2.2 := by
      have state : (onlineStep P n m 0 T ε G false S ω)^[norm+(cb+2)] q.1 =
          (step^[norm+(cb+2)] q).1 := (congrArg Prod.fst rawRun).symm
      rw [state]
      exact nextQuiet
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let seen := Function.update (fun _ : Fin (slots+1) => 0) root v.history.2.2.length
    have complete : counter^[norm+(cb+2)+startTime] (({G := G} : InteractionState),fun _ => 0) =
        (((onlineStep P n m 0 T ε G false S ω)^[norm+(cb+2)] q.1),seen) := by
      rw [Function.iterate_add_apply]
      have initial : counter^[startTime] (({G := G} : InteractionState),fun _ => 0) = (q.1,seen) := rootCounter
      rw [initial]
      exact schedulerCounter_of_no_draw slots P n m T ε G S q.1 tapes seen ω (norm+(cb+2)) rawHistory
    have initialPosition : BernsteinCheckpointTime P slots n m T ε G S tapes 0
        (({G := G} : InteractionState),tapes) := ⟨rfl⟩
    have counted := bernsteinMonitor_advance_counter (decomposition := callback) (piece := loc.child)
      (ticks := norm+(cb+2)+startTime) initialPosition (by simpa [bernsteinMonitorAt] using complete)
    have sameDraws : parked.history.2.2 = v.history.2.2 := nativeVisible.2.2.2.2
    rw [← clock]
    apply bernsteinObserve_first_callback (callback := startTime) (elapsed := elapsed) early (Or.inl atCallback) slot
    · exact bernsteinFirstParked_ordinal decomposer n m T φ G false strategy (tapes root) nativeTicks
        sourceRunning sourceLive sourceYield (by rw [published]; rfl)
    · dsimp only
      intro i hi
      change (step^[i] (step^[startTime+1] (({G := G} : InteractionState),tapes))).1 ∉
        schedulerPauseEvent callback loc.child
      rw [shifted i]
      exact fun hit => hit.elim (noEvents i hi).1 (noEvents i hi).2.1
    · dsimp only
      intro i hi
      change (step^[i] (step^[startTime+1] (({G := G} : InteractionState),tapes))).1 ∉
        schedulerLiveEntry slots loc.resume root
      rw [shifted i]
      exact fun hit => (noEvents i hi).2.2 hit.2.2.1
    · rw [clock]
      simpa [seen,sameDraws] using congrFun counted root
    · exact bernsteinParkedTape decomposer n m T φ G false strategy (tapes root) nativeTicks
        sourceRunning sourceLive sourceYield
  · refine ⟨?_,strideRoot,?_⟩
    · exact (controls 38 (by decide)).trans logBase
    · rw [configuredStrength]
      exact strengthKept.trans strengthAtCallback


end AdaptiveRefresh.Main.Reduction


open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private frameAddressSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameStrideSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameCursorFinish from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
theorem solution :
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (first : Bool) (origin : ArithmeticState)
    (scanBlock : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (retireBlock : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (replayBlock : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory first limit origin s.machine)
    (allocationBudget : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
    (Keep : InteractionState → (Fin (slots+1) → BucketTape) → Prop)
    (keepInitially : Keep s tapes)
    (keepAdmin : ∀ q unread ticks, Keep q unread → 3*q.machine.nm 0 < 8*2^bits →
      let r := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      r.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine r.machine →
      (∀ i < ticks, coordinator ≤ ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc) → Keep r unread)
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (observeInitially : Observe s ready.pieces tapes)
    (observeAdmin : ∀ q unread ticks {before after : List PieceBatch}
      (old : SchedulerLiveLedger regs before q.machine),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerLiveLedger regs after t.machine,
      Observe q old unread → 3*q.machine.nm 0 < 8*2^bits →
      q.machine.nr 2 = bits → q.machine.nr 56 = floor → q.machine.nr 57 = 8*2^bits →
      t.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine t.machine →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread)
    (Account : ∀ (records work : ℕ) {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → Prop)
    (accountInitially : Account 0 0 ready.pieces)
    (accountAdmin : ∀ records work available {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r),
      records ≤ available → SchedulerAdministrativeFrame q r →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Account records work old → Account available work next)
    (arenaFloor : floor = 32*2^bits) (packedBound : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activate : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      edit ∈ edits →
      BernsteinReplayEdits scan (edit::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory first limit origin q.machine →
      Keep q unread →
      Observe q state.pieces unread →
      q.machine.nr 59+(edit::rest).countP PieceEdit.creates ≤ limit →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∀ records spent, records+pieceEditRecords edit ≤ frameRecordCount edits → Account records spent state.pieces →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan edit) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory first limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+(if edit.creates then 1 else 0) ∧
          (first = true → ticks ≤ activationRate*pieceEditRecords edit) ∧ Keep advanced.1 advanced.2 ∧
          Account (records+pieceEditRecords edit) (spent+ticks) next.pieces ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory first limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        ∃ administrative active, t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (first = true → active ≤ activationRate*frameRecordCount edits) ∧
          Account (frameRecordCount edits) active finished.pieces ∧ Observe t.1 finished.pieces t.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length prepass)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length prepass).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor) (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (visible : readOutput (activeChildState s.machine childPC) = frame.H)
    (source : ValidDecompositionTrace C φ n m [] (frame::later))
    (space : frame.H.length+4 ≤ 2^bits) (limitPos : 2 ≤ limit)
    (reserved : limit ≤ 2^bits-2-frame.H.length)
    (firstTag : s.machine.nr 63 = 0),
    ∃ callbackTicks normalizeTicks pieces,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*frame.H.length+1)+((8*bits+54)*frame.H.length+2)+
        7+((8*bits+60)*frame.H.length+2)+7 ∧
      let step := bernsteinRoutedStep slots P n m T ε G S
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      let report := readOutput (activeChildState t.1.machine childPC)
      let edits := initialSamplerEdits pieces
      let samplers := edits.foldl advancePieceBatches []
      let original := pieces.map PieceBatch.checkpoint
      ∃ ready : SchedulerPassInvariant regs prepass childPC bits 1 floor report
          ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits t.1,
        StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
        BernsteinReplayMemory true limit origin.machine t.1.machine ∧
        BernsteinSamplerArchive strength maxBirth slots B η ready.pieces t.2 authority ∧
        decodeEdits report.length report = some edits ∧
        applyPieceEdits [] edits = some (samplers.map PieceBatch.checkpoint) ∧
        ValidDecomposition C φ n m frame.G original ∧ ValidDecompositionTrace C φ n m original later ∧
        List.Forall₂ SamplerMatchesPiece pieces samplers ∧ t.1.machine.nr 63 = 1 ∧
        t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
        t.2 = tapes ∧ (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
        origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
        (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
          s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
          origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
        frameRecordCount edits ≤ frame.H.length ∧
        origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = frame.H.length ∧
        (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
        t.1.machine.nr 61 = 2*2^bits ∧
        t.1.machine.nr 59 = 2 ∧
        (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
          normalizePre.length ≤ v.machine.pc ∧
          v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length prepass).length) ∧
        t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
        (∀ forbidden,
          (forbidden < callbackPre.length ∨
            callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
          (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
          ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
          v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
          (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
            callbackPre.length < prepass → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (rootSlot : 1 ≤ slots) (positive : 0 < n) (dense : n < m) (capacity : G.length ≤ m)
    (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy (tapes ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)),
    bernsteinInitialized_firstReplaySpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy ω tapes rootSlot positive dense capacity unit limitPos configuredStrength success arena) :=
  ⟨@bernsteinExecuteFrame_certified,
    @bernsteinFirstFrame_prepare,
    @bernsteinInitialized_firstReplay⟩

#print axioms solution
