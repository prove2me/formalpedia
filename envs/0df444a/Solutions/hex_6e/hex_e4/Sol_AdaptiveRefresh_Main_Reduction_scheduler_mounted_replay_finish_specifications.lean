-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_mounted_replay_finish_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:26:07.055379+00:00
-- url     : https://prove2.me/submissions/5748fbd2-d43d-4104-9276-92a3dca4349e

import Definitions.hex_a7.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch
import Theorems.hex_ef.hex_98.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_commit_specifications_part
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications
import Theorems.hex_d9.hex_6f.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_activation_specifications_part
import Theorems.hex_6e.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_configuration_specifications
import Theorems.hex_ec.hex_c6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_calibration_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_e6.hex_47.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_input_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
import Theorems.hex_91.hex_97.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_deletion_height_bounds
import Theorems.hex_21.hex_43.Thm_AdaptiveRefresh_Main_Reduction_scheduler_mounted_replay_prefix_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private relocateKernel from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

universe bundle_u1

set_option linter.defProp false in
private abbrev scheduler_native_activation_specifications := @scheduler_installed_runs_specifications.2.1

set_option linter.defProp false in
private abbrev onlineStep_live_work := @scheduler_native_activation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerCounter_of_no_draw := @scheduler_native_activation_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_delivery_monitor_specifications := @scheduler_probability_specifications.{bundle_u1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.1

set_option linter.defProp false in
private abbrev routedReadRun_tape_view := @scheduler_delivery_monitor_specifications.{bundle_u1}.1

set_option linter.defProp false in
private abbrev schedulerMonitor_physical := @scheduler_delivery_monitor_specifications.{0}.2.1

set_option linter.defProp false in
private abbrev SchedulerPrivateCommitFrame.directory := @scheduler_child_commit_specifications_part.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerPrivateCommitFrame.metadata := @scheduler_child_commit_specifications_part.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerPrivateCommitFrame.saved_child := @scheduler_child_commit_specifications_part.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerChild_to_dispatch := @scheduler_child_commit_specifications_part.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerErase_virtual_resume := @scheduler_sampler_activation_specifications_part.2.1

set_option linter.defProp false in
private abbrev schedulerSampler_activation_ready := @scheduler_sampler_activation_specifications_part.2.2.1

set_option linter.defProp false in
private abbrev samplerActivation_parkedCheckpoint := @scheduler_sampler_activation_specifications_part.2.2.2

set_option linter.defProp false in
private abbrev configurableAdditive_run := @scheduler_sampler_configuration_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev configurableAdditive_yield_iff := @scheduler_sampler_configuration_specifications.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev SchedulerSamplerCheckpoint.resume := @scheduler_sampler_lifetime_specifications.1

set_option linter.defProp false in
private abbrev samplerLifetime_visibleCheckpoint := @scheduler_sampler_lifetime_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerDrawCount_le_ticks := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerCalibrationFrame.trans := @scheduler_calibration_specifications.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.unchanged := @scheduler_ledger_invariant_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.count_le := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.rows_bound := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildInputArrays.preserve_cells := @scheduler_child_input_specifications.{0, 0}.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.preserve_bank := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildCheckpoint.output_count_le_birth := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_ledger_address_outside_io := @scheduler_ledger_specifications.2.2.1

set_option linter.defProp false in
private abbrev mountedEdit_le_contextAddress := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev onlineRun_same_outputs_graph := @scheduler_yield_guard_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev resumeYield_no_charge := @scheduler_yield_guard_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

private theorem sampler_pause_machine (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (ω : BucketTape) (s : InteractionState) (running : s.done = false) (live : s.machine.halted = false)
    (fetch : P[s.machine.pc]? = some .yield) :
    (pausedYield P n m 0 T η G true ω s).machine = {s.machine with pc := s.machine.pc+1} := by
  simp [pausedYield,onlineStep,running,live,fetch,deliver_empty_message]

set_option linter.defProp false in
private abbrev PieceBatch.mountedEdit_checkpoint_live_sublist := @piece_batch_specifications.2.1

set_option linter.defProp false in
private abbrev denseBoundary_pieceEditRecords_sum_of_decode := @piece_batch_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev mountedEdit_onlineStep_draws := @tape_replay_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_child_callback_charge := @scheduler_cost_specifications.2.2.1

open private contractedRow from Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant

set_option linter.defProp false in
private abbrev frameCursor_advance := @scheduler_prepass_execution_specifications.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev SchedulerBirthInputBlock.preserve := @scheduler_birth_input_specifications.2.1

private theorem SchedulerPrivateCommitFrame.keeps_prepared_cell {s mounted t : ArithmeticState}
    {slots rowCap selected : ℕ} (commit : SchedulerPrivateCommitFrame slots rowCap mounted t)
    (slot : mounted.nr 1 = selected) (floor : mounted.nr 56 = s.nr 56)
    (metadata : mounted.nr 57 = s.nr 57)
    {i : ℕ} (above : 3*(slots*rowCap+1) < i) (room : i < s.nr 56)
    (separate : i < metadataHead (atContext s selected) ∨ metadataHead (atContext s selected)+9 ≤ i)
    (prepared : mounted.nm i = s.nm i ∧ mounted.rm i = s.rm i) :
    t.nm i = s.nm i ∧ t.rm i = s.rm i := by
  have address : metadataHead mounted = metadataHead (atContext s selected) := by
    simp [metadataHead,slot,metadata,atContext]
  have kept := commit.arrays i above (by rwa [floor]) (by rwa [address])
  exact ⟨kept.1.trans prepared.1,kept.2.trans prepared.2⟩

private theorem SchedulerPrivateArrays.of_commit {s mounted t : ArithmeticState}
    {slots rowCap upper selected allocation : ℕ} (commit : SchedulerPrivateCommitFrame slots rowCap mounted t)
    (slot : mounted.nr 1 = selected) (floor : mounted.nr 56 = s.nr 56)
    (metadata : mounted.nr 57 = s.nr 57) (stride : mounted.nr 41 = s.nr 41)
    (tag : mounted.nr 63 = s.nr 63) (base : mounted.nr 58 = s.nr 58+allocation)
    (prepared : ∀ i < upper, mounted.nm i = s.nm i ∧ mounted.rm i = s.rm i)
    (before : SchedulerCalibrationFrame s mounted) :
    SchedulerPrivateArrays (3*(slots*rowCap+1)) upper selected s t allocation := by
  refine ⟨(commit.control 57 (by decide)).trans metadata,(commit.control 41 (by decide)).trans stride,
    (commit.control 63 (by decide)).trans tag,(commit.control 58 (by decide)).trans base,?_,
    before.trans ⟨commit.control 38 (by decide),commit.control 61 (by decide),commit.samplerStrength⟩⟩
  intro i above below room separate
  exact commit.keeps_prepared_cell slot floor metadata above room separate (prepared i below)

private theorem SchedulerPrivateTransition.of_commit {s mounted t : ArithmeticState} {slot slots rowCap : ℕ}
    (frame : SchedulerPrivateCommitFrame slots rowCap mounted t)
    (selected : mounted.nr 1 = slot) (width : mounted.nr 2 = s.nr 2) (offset : mounted.nr 56 = s.nr 56)
    (mountBanks : ∀ ctx < 2^s.nr 2, 0 < ctx → ctx ≠ slot → ∀ i,
      contextBankView mounted.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView mounted.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i) :
    SchedulerPrivateTransition s t slot := by
  refine ⟨(frame.control 2 (by decide)).trans width,(frame.control 56 (by decide)).trans offset,?_⟩
  intro ctx fit positive other i
  have parked := frame.others ctx (by rwa [width]) positive (by rwa [selected]) i
  rw [width,offset] at parked
  have original := mountBanks ctx fit positive other i
  exact ⟨parked.1.trans original.1,parked.2.trans original.2⟩

set_option linter.defProp false in
private abbrev sampler_deletion_height_growth := @scheduler_sampler_deletion_height_bounds.1

set_option linter.defProp false in
private abbrev sampler_deletion_height_shrink := @scheduler_sampler_deletion_height_bounds.2

private theorem SchedulerSamplerCheckpoint.deletion_height {strength : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused) (msg : EncodedUpdate)
    (reply : S paused.history = msg) (strengthPos : 1 ≤ strength) (valid : ValidGraph b.start.parent.length b.start.live)
    (unit : UnweightedInput b.start.live) (positive : 0 < η) (draws : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (unique : (paused.G.map Edge.id).Nodup) (ticks : ℕ) :
    let P := configurableAdditiveProgram 2000 2001
    let n := b.start.parent.length
    let m := b.start.live.length
    let ch := resumeYield n m 0 m true paused msg
    let v := (onlineStep P n m 0 m η b.start.live true S ω)^[ticks] ch
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    v.machine.nm 0+paused.history.2.2.length ≤ paused.machine.nm 0+v.history.2.2.length ∧
      paused.machine.nm 0 ≤ v.machine.nm 0+2*(ticks+1) := by
  dsimp only
  intro running vRunning vLive fetch earlier
  let n := b.start.parent.length
  let m := b.start.live.length
  let source := RAMImplementation.sampledRefreshProgram strength
  let configured := configurableAdditiveProgram 2000 2001
  let standard := onlineStep source n m 0 m η b.start.live true S ω
  let base := interaction source n m 0 m η b.start.live true S ω saved.tick
  let step := standard base
  let actual := standard^[ticks] step
  let ch := resumeYield n m 0 m true paused msg
  let v := (onlineStep configured n m 0 m η b.start.live true S ω)^[ticks] ch
  let supply := supplyRealParameter 2000 (10000*strength : ℕ) ∘ supplyRealParameter 2001 0
  have start : ch = supply step := by
    dsimp only [step,base,standard,supply,Function.comp_apply]
    simpa only [interaction,Function.iterate_succ_apply'] using saved.resume msg reply
  have actualView : v = supply actual := by
    dsimp only [v,actual]
    rw [start,configurableAdditive_run]
  change configured[v.machine.pc]? = some .yield at fetch
  change ch.done = false at running
  change v.done = false at vRunning
  change v.machine.halted = false at vLive
  change v.outputs = ch.outputs at earlier
  rw [actualView] at fetch vRunning vLive earlier
  rw [start] at running earlier
  have sourceYield : source[actual.machine.pc]? = some .yield :=
    (configurableAdditive_yield_iff strength actual.machine.pc).mp fetch
  have height := sampler_deletion_height_growth strength n m m η b.start.live S ω strengthPos valid le_rfl unit positive draws
    saved.tick ticks saved.live.1 saved.live.2.1 saved.live.2.2 running vRunning vLive sourceYield earlier
  have oldCount : paused.machine.nm 0 = base.machine.nm 0 := by
    have state := congrArg (fun s : InteractionState => s.machine.nm 0) saved.saved
    have machine := sampler_pause_machine source n m m η b.start.live ω base saved.live.1 saved.live.2.1 saved.live.2.2
    have same := congrArg (fun s : ArithmeticState => s.nm 0) machine
    exact state.trans same
  have visibility := pausedYield_visible_frame (ω := ω) (b := 0) (T := m) (n := n) (m := m) (ε := η)
    (G := b.start.live) (dec := true) saved.live.1 saved.live.2.1 saved.live.2.2
  have oldDraws : paused.history.2.2 = base.history.2.2 :=
    (congrArg (fun s : InteractionState => s.history.2.2) saved.saved).trans visibility.2.2.2.2
  have oldGraph : paused.G = base.G := (congrArg InteractionState.G saved.saved).trans visibility.2.1
  have shrink := sampler_deletion_height_shrink strength n m m η b.start.live S ω strengthPos valid le_rfl unit positive draws
    saved.tick ticks (by rwa [oldGraph] at unique) saved.live.1 saved.live.2.1 saved.live.2.2
    running vRunning vLive sourceYield earlier
  change v.machine.nm 0+paused.history.2.2.length ≤ paused.machine.nm 0+v.history.2.2.length ∧
    paused.machine.nm 0 ≤ v.machine.nm 0+2*(ticks+1)
  rw [actualView,oldCount,oldDraws]
  exact ⟨height,shrink⟩

private noncomputable def SchedulerLiveLedger.erase {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (selected : PieceBatch) (member : selected ∈ batches) (id : ℕ)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (resolved : nextRows = Function.update live.rows (live.slot selected.start.key)
      (fun i => (readOutput child.machine)[i]?.bind (contractedRow selected.checkpoint)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = live.slot k)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (delivered : child.G = (eraseFromPiece selected.checkpoint id).live)
    (stored : StoredChild regs (atContext t (live.slot selected.start.key)) child.machine)
    (otherStored : ∀ b ∈ batches, b.start.key ≠ selected.start.key →
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (live.slot selected.start.key))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, b.start.key ≠ selected.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge selected.start.key id)) t := by
  let key := selected.start.key
  let edit (b : PieceBatch) := if b.start.key = key then {b with erasedRev := id::b.erasedRev} else b
  let paused := Function.update live.paused key child
  let buffers := Function.update live.buffers key buffer
  have sameKey (b : PieceBatch) : (edit b).start.key = b.start.key := by dsimp [edit]; split <;> rfl
  have selected_at (b : PieceBatch) (hb : b ∈ batches) (same : b.start.key = key) : b = selected :=
    List.inj_on_of_nodup_map live.keys hb member same
  have differentSlot (b : PieceBatch) (hb : b ∈ batches) (other : b.start.key ≠ key) :
      live.slot b.start.key ≠ live.slot key := by
    intro eq
    exact other (congrArg (fun b : PieceBatch => b.start.key) (List.inj_on_of_nodup_map live.slots hb member eq))
  change SchedulerLiveLedger regs (batches.map edit) t
  refine {
    slot := live.slot
    paused := paused
    buffers := fun k => {buffers k with nm := t.nm,rm := t.rm,nr := Function.update (buffers k).nr 56 (t.nr 56)}
    rows := nextRows
    nodes := nextNodes
    directory := directory
    keys := by simpa [List.map_map,Function.comp_def,sameKey] using live.keys
    slots := by simpa [List.map_map,Function.comp_def,sameKey] using live.slots
    absent := ?_
    allocated := ?_
    nextFits := by rw [next,bits]; exact live.nextFits
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := ?_
    projected := ?_
    inactive := ?_
    ledger := ledger }
  · intro k cannot
    exact live.absent k (fun b hb => by simpa [sameKey] using cannot (edit b) (List.mem_map_of_mem hb))
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    simpa only [sameKey,next] using live.allocated before beforeMem
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey]
    by_cases h : before.start.key = key
    · simpa [paused,h,key] using stored
    · simpa [paused,Function.update_of_ne h] using otherStored before beforeMem h
  · intro b hb j
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    have protect : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    rw [sameKey]
    by_cases h : before.start.key = key
    · simpa [buffers,h,key,Function.update_of_ne protect] using metadata j
    · simpa [buffers,Function.update_of_ne h,Function.update_of_ne protect] using otherMetadata before beforeMem h j
  · intro b hb
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey]
    by_cases h : before.start.key = key
    · have same := selected_at before beforeMem h
      subst before
      simpa [paused,edit,key,PieceBatch.checkpoint] using delivered
    · simpa [paused,edit,h,Function.update_of_ne h] using live.graph before beforeMem
  · intro b hb i
    obtain ⟨before,beforeMem,rfl⟩ := List.mem_map.mp hb
    rw [sameKey,resolved]
    by_cases h : before.start.key = key
    · have same := selected_at before beforeMem h
      subst before
      simp [paused,edit,key,PieceBatch.checkpoint,contractedRow,eraseFromPiece] <;> rfl
    · have different : live.slot before.start.key ≠ live.slot selected.start.key := differentSlot before beforeMem h
      rw [Function.update_of_ne different]
      simpa [paused,edit,h,Function.update_of_ne h] using live.projected before beforeMem i
  · intro ctx absent i
    have cannot : ∀ b ∈ batches, live.slot b.start.key ≠ ctx := by
      intro b hb
      simpa only [sameKey] using absent (edit b) (List.mem_map_of_mem hb)
    simpa [resolved,Function.update_of_ne (cannot selected member).symm] using live.inactive ctx cannot i

private noncomputable def SchedulerLiveLedger.birth {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key : ℕ) (parents : List ℕ) (edges : Graph)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (fresh : ∀ b ∈ batches, b.start.key ≠ key)
    (resolved : nextRows = Function.update live.rows (s.nr 59)
      (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge parents)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = Function.update live.slot key (s.nr 59) k)
    (next : t.nr 59 = s.nr 59+1) (room : t.nr 59 ≤ 2^t.nr 2) (positive : 2 ≤ s.nr 59)
    (delivered : child.G = edges)
    (stored : StoredChild regs (atContext t (s.nr 59)) child.machine)
    (otherStored : ∀ b ∈ batches,
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (s.nr 59))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t := by
  let born := initialPieceBatch (newPiece key parents edges)
  let slot := Function.update live.slot key (s.nr 59)
  let paused := Function.update live.paused key child
  let buffers := Function.update live.buffers key buffer
  have bornKey : born.start.key = key := rfl
  have bornCtx : slot born.start.key = s.nr 59 := by simp [bornKey,slot]
  have previous (b : PieceBatch) (hb : b ∈ batches) : slot b.start.key = live.slot b.start.key :=
    Function.update_of_ne (fresh b hb) _ _
  change SchedulerLiveLedger regs (born::batches) t
  refine {
    slot := slot
    paused := paused
    buffers := fun k => {buffers k with nm := t.nm,rm := t.rm,nr := Function.update (buffers k).nr 56 (t.nr 56)}
    rows := nextRows
    nodes := nextNodes
    directory := directory
    keys := ?_
    slots := ?_
    absent := ?_
    allocated := ?_
    nextFits := room
    children := ?_
    metadata := ?_
    bufferBanks := fun _ _ => ⟨rfl,rfl,by simp⟩
    graph := ?_
    projected := ?_
    inactive := ?_
    ledger := ledger }
  · simp only [List.map_cons,List.nodup_cons,bornKey]
    exact ⟨by rintro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h; exact fresh b hb eq,live.keys⟩
  · simp only [List.map_cons,List.nodup_cons,bornCtx]
    rw [show (batches.map fun b => slot b.start.key) = (batches.map fun b => live.slot b.start.key) from
      List.map_congr_left previous]
    exact ⟨by rintro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h; have := (live.allocated b hb).2; omega,live.slots⟩
  · intro k absent
    have ne : k ≠ key := fun same => absent born (by simp) (bornKey.trans same.symm)
    change Function.update live.slot key (s.nr 59) k = 0
    rw [Function.update_of_ne ne]
    exact live.absent k (fun b hb => absent b (List.mem_cons_of_mem _ hb))
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx,next]
      omega
    · rw [previous b hb,next]
      exact ⟨(live.allocated b hb).1,(live.allocated b hb).2.trans (by omega)⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simpa [bornKey,paused] using stored
    · simpa [previous b hb,paused,Function.update_of_ne (fresh b hb)] using otherStored b hb
  · intro b hb j
    have protect : childMetadataRegisters[j.val]'j.isLt ≠ 56 := by fin_cases j <;> decide
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simpa [bornKey,buffers,Function.update_of_ne protect] using metadata j
    · simpa [previous b hb,buffers,Function.update_of_ne protect,Function.update_of_ne (fresh b hb)] using otherMetadata b hb j
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simpa [born,bornKey,paused,initialPieceBatch,newPiece,PieceBatch.checkpoint] using delivered
    · simpa [paused,Function.update_of_ne (fresh b hb)] using live.graph b hb
  · intro b hb i
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [bornCtx]
      simp [resolved,bornKey,paused,born,initialPieceBatch,newPiece,PieceBatch.checkpoint,contractedRow] <;> rfl
    · have different : live.slot b.start.key ≠ s.nr 59 := Nat.ne_of_lt (live.allocated b hb).2
      simpa [resolved,previous b hb,paused,Function.update_of_ne different,Function.update_of_ne (fresh b hb)] using
        live.projected b hb i
  · intro ctx absent i
    have newAway : ctx ≠ s.nr 59 := fun equal => absent born (by simp) (bornCtx.trans equal.symm)
    rw [resolved,Function.update_of_ne newAway]
    exact live.inactive ctx (fun b hb => by simpa [previous b hb] using absent b (List.mem_cons_of_mem _ hb)) i

set_option linter.defProp false in
private abbrev SchedulerEraseMountTrace.routed := @scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerMonitor_compiled_yield := @scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.1

noncomputable def SchedulerPassInvariant.rejoin_live_edit {regs : List (Bool × ℕ)}
    {entry childPC bits floor : ℕ} {rows : Graph} {scan : FrameScanState}
    {edit : PieceEdit} {rest : List PieceEdit} {s t : InteractionState}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan (edit::rest) s)
    (key : ℕ) (isLive : (∃ id, edit = .eraseEdge key id) ∨ ∃ parents edges, edit = .create key parents edges)
    (unmarked : scan.ranks key = 0)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (root : t.machine.nr 1 = 1) (width : t.machine.nr 2 = bits) (offset : t.machine.nr 56 = floor)
    (stride : t.machine.nr 12 = 2*2^bits)
    (rootN : contextBankView t.machine.nm floor bits 1 = contextBankView s.machine.nm floor bits 1)
    (rootR : contextBankView t.machine.rm floor bits 1 = contextBankView s.machine.rm floor bits 1)
    (remaining : t.machine.nr 60 = frameRecordCount rest)
    (advanced : t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1))
    (marks : ∀ k, t.machine.nm (frameRemovalAddress bits floor k) = s.machine.nm (frameRemovalAddress bits floor k))
    (world : SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t.machine) :
    SchedulerPassInvariant regs entry childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t := by
  let before := ready.cursor
  have gone : frameRecordCount (edit::rest) ≤ rows.length := by
    obtain ⟨fuel,decoded⟩ := before.decodes
    have length := denseBoundary_pieceEditRecords_sum_of_decode decoded
    rw [List.length_drop] at length
    exact length.trans_le (Nat.sub_le _ _)
  have count : frameRecordCount (edit::rest) = pieceEditRecords edit+frameRecordCount rest := rfl
  have space : rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit =
      rows.length-frameRecordCount rest := by omega
  have rootBuffer : readOutput (activeChildState t.machine childPC) = rows := by
    rw [← before.buffer]
    simp [readOutput,activeChildState,root,width,offset,before.slot,before.width,before.offset,rootN,rootR]
  have stays : (advanceFrameReplay scan edit).ranks = scan.ranks := by
    rcases isLive with ⟨id,rfl⟩ | ⟨parents,edges,rfl⟩ <;> rfl
  have result : (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit := by
    rcases isLive with ⟨id,rfl⟩ | ⟨parents,edges,rfl⟩ <;> simp [advanceFrameReplay,unmarked]
  refine ⟨frameCursor_advance before pc live running rootBuffer (root.trans before.slot.symm) (width.trans before.width.symm)
    (offset.trans before.offset.symm) (stride.trans before.stride.symm) (by rw [remaining,before.count,count]; omega)
    (by rwa [space]),?_,?_,by simpa only [result] using world⟩
  · rcases isLive with ⟨id,rfl⟩ | ⟨parents,edges,rfl⟩ <;>
      simp [advanceFrameReplay,ready.remaining,frameRecordCount]
  · intro k
    rw [stays,marks]
    exact ready.table k

set_option linter.defProp false in
private abbrev schedulerReplay_live_unmarked := @scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.2.2.1

noncomputable def SchedulerPassInvariant.rejoin_child_callback {regs : List (Bool × ℕ)}
    {entry childPC bits floor : ℕ} {rows : Graph} {scan : FrameScanState}
    {edit : PieceEdit} {rest : List PieceEdit} {s mounted t : InteractionState}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan (edit::rest) s)
    (key : ℕ) (liveEdit : (∃ id, edit = .eraseEdge key id) ∨ ∃ parents edges, edit = .create key parents edges)
    (unmarked : scan.ranks key = 0) (rootFits : 1 < 2^bits) (active : 2 ≤ mounted.machine.nr 1)
    (width : mounted.machine.nr 2 = bits) (offset : mounted.machine.nr 56 = floor)
    (mountedStride : mounted.machine.nr 61 = 2*2^bits)
    (mountedNat : contextBankView mounted.machine.nm floor bits 1 = contextBankView s.machine.nm floor bits 1)
    (mountedReal : contextBankView mounted.machine.rm floor bits 1 = contextBankView s.machine.rm floor bits 1)
    (mountedMarks : ∀ k, mounted.machine.nm (frameRemovalAddress bits floor k) = s.machine.nm (frameRemovalAddress bits floor k))
    (remaining : mounted.machine.nr 60 = frameRecordCount rest)
    (advanced : mounted.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1))
    (returned : t.machine.pc = entry) (alive : t.machine.halted = false) (running : t.done = false)
    (root : t.machine.nr 1 = 1) (stride : t.machine.nr 12 = mounted.machine.nr 61)
    (control : ∀ j, j ∈ ([2,19,28,38,41,56,57,58,59,60,61] : List ℕ) → t.machine.nr j = mounted.machine.nr j)
    (otherBanks : ∀ ctx < 2^mounted.machine.nr 2, 0 < ctx → ctx ≠ mounted.machine.nr 1 → ∀ i,
      contextBankView t.machine.nm (mounted.machine.nr 56) (mounted.machine.nr 2) ctx i =
        contextBankView mounted.machine.nm (mounted.machine.nr 56) (mounted.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (mounted.machine.nr 56) (mounted.machine.nr 2) ctx i =
        contextBankView mounted.machine.rm (mounted.machine.nr 56) (mounted.machine.nr 2) ctx i)
    (coord : ∀ i, (∀ k, i ≠ 8*k+1 ∧ i ≠ 8*k+3 ∧ i ≠ 8*k+5) →
      contextBankView t.machine.nm (mounted.machine.nr 56) (mounted.machine.nr 2) 0 i =
        contextBankView mounted.machine.nm (mounted.machine.nr 56) (mounted.machine.nr 2) 0 i)
    (world : SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t.machine) :
    SchedulerPassInvariant regs entry childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t := by
  have preserved := otherBanks 1 (by rwa [width]) (by decide) (by omega)
  rw [width,offset] at preserved
  apply ready.rejoin_live_edit key liveEdit unmarked returned alive running root
    ((control 2 (by decide)).trans width) ((control 56 (by decide)).trans offset) (stride.trans mountedStride)
    ((funext fun i => (preserved i).1).trans mountedNat) ((funext fun i => (preserved i).2).trans mountedReal)
    ((control 60 (by decide)).trans remaining) ((control 28 (by decide)).trans advanced) _ world
  intro k
  have same := coord (8*k+7) (by omega)
  have before : t.machine.nm (frameRemovalAddress bits floor k) =
      mounted.machine.nm (frameRemovalAddress bits floor k) := by
    simpa only [width,offset,contextBankView,frameRemovalAddress,Nat.add_assoc] using same
  exact before.trans (mountedMarks k)

set_option linter.defProp false in
private abbrev schedulerReplay_mountBirth := @scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem SchedulerLiveLedger.transport_paused {regs : List (Bool × ℕ)} {a b : List PieceBatch}
    {t : ArithmeticState} (h : a = b) (ledger : SchedulerLiveLedger regs a t) :
    (cast (congrArg (fun batches => SchedulerLiveLedger regs batches t) h) ledger).paused = ledger.paused := by
  cases h
  rfl

private theorem SchedulerLiveLedger.transport_slot {regs : List (Bool × ℕ)} {a b : List PieceBatch}
    {t : ArithmeticState} (h : a = b) (ledger : SchedulerLiveLedger regs a t) :
    (cast (congrArg (fun batches => SchedulerLiveLedger regs batches t) h) ledger).slot = ledger.slot := by
  cases h
  rfl

noncomputable def SchedulerLiveLedger.commit_birth {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {s mounted t : ArithmeticState} {slots rowCap : ℕ}
    (live : SchedulerLiveLedger regs batches s) (key : ℕ) (parents : List ℕ) (edges : Graph)
    (child : InteractionState) (nextPC : ℕ) (nextNodes : ℕ → List ℕ)
    (callback : SchedulerPrivateCommitFrame slots rowCap mounted t)
    (selected : mounted.nr 1 = s.nr 59) (allocated : 2 ≤ s.nr 59)
    (next : mounted.nr 59 = s.nr 59+1) (fit : s.nr 59+1 ≤ 2^mounted.nr 2)
    (fresh : ∀ b ∈ batches, b.start.key ≠ key)
    (width : mounted.nr 2 = s.nr 2) (offset : mounted.nr 56 = s.nr 56) (metadataReg : mounted.nr 57 = s.nr 57)
    (directory : ∀ k, mounted.nm (pieceContextAddress mounted k) = Function.update live.slot key (s.nr 59) k)
    (banks : ∀ ctx < 2^mounted.nr 2, 0 < ctx → ctx ≠ mounted.nr 1 → ∀ i,
      contextBankView mounted.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView mounted.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (preserved : ∀ b ∈ batches, ∀ j : Fin 9,
      mounted.nm (metadataHead (atContext s (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val))
    (metadataSpace : ∀ b ∈ batches,
      3*(slots*rowCap+1) < metadataHead (atContext s (live.slot b.start.key)) ∧
      metadataHead (atContext s (live.slot b.start.key))+9 ≤ s.nr 56)
    (childGraph : child.G = edges)
    (stored : StoredChild regs (atContext t (mounted.nr 1)) child.machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead mounted+j.val) =
      if j.val = 8 then nextPC else mounted.nr (childMetadataRegisters[j.val]'j.isLt))
    (book : SchedulerLedgerContents t
      (Function.update live.rows (mounted.nr 1) (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge parents))) nextNodes) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t := by
  let saved := {mounted with nr := Function.update mounted.nr 54 nextPC}
  have old_slot (b : PieceBatch) (hb : b ∈ batches) :
      live.slot b.start.key < 2^mounted.nr 2 ∧ 0 < live.slot b.start.key ∧ live.slot b.start.key ≠ mounted.nr 1 := by
    have bounds := live.allocated b hb
    rw [selected]
    exact ⟨bounds.2.trans_le (by omega),by omega,by omega⟩
  have head (k : ℕ) : metadataHead (atContext mounted k) = metadataHead (atContext s k) := by
    simp [metadataHead,atContext,metadataReg]
  refine live.birth key parents edges child saved nextNodes _ fresh (by rw [selected]) book
    (fun k => (callback.directory k).trans (directory k)) ((callback.control 59 (by decide)).trans next)
    (by rw [callback.control 59 (by decide),callback.control 2 (by decide),next]; exact fit)
    allocated childGraph (by rwa [selected] at stored) ?_ ?_ ?_
  · intro b hb
    obtain ⟨small,positive,other⟩ := old_slot b hb
    exact callback.saved_child ((live.children b hb).preserve_bank offset width
      (funext fun i => (banks _ small positive other i).1) (funext fun i => (banks _ small positive other i).2)) small positive other
  · intro j
    have place : metadataHead (atContext t (s.nr 59)) = metadataHead mounted := by
      simp [metadataHead,atContext,callback.control 57 (by decide),selected]
    rw [place,metadata]
    fin_cases j <;> simp [saved,childMetadataRegisters]
  · intro b hb j
    obtain ⟨above,below⟩ := metadataSpace b hb
    have keep := callback.metadata (old_slot b hb).2.2 (by rwa [head]) (by rwa [head,offset]) j
    rw [head] at keep
    exact keep.trans ((preserved b hb j).trans (live.metadata b hb j))

noncomputable def SchedulerLiveLedger.commit_erase {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {s mounted t : ArithmeticState} {slots rowCap : ℕ}
    (live : SchedulerLiveLedger regs batches s) (b : PieceBatch) (member : b ∈ batches) (id : ℕ)
    (child : InteractionState) (nextPC : ℕ) (nextNodes : ℕ → List ℕ)
    (callback : SchedulerPrivateCommitFrame slots rowCap mounted t)
    (selected : mounted.nr 1 = live.slot b.start.key)
    (width : mounted.nr 2 = s.nr 2) (offset : mounted.nr 56 = s.nr 56) (metadataReg : mounted.nr 57 = s.nr 57)
    (next : mounted.nr 59 = s.nr 59)
    (high : ∀ i, s.nr 56 ≤ i → mounted.nm i = s.nm i) (real : mounted.rm = s.rm)
    (oldMetadata : ∀ a ∈ batches, ∀ j : Fin 9,
      mounted.nm (metadataHead (atContext s (live.slot a.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot a.start.key))+j.val))
    (metadataSpace : ∀ a ∈ batches,
      3*(slots*rowCap+1) < metadataHead (atContext s (live.slot a.start.key)) ∧
      metadataHead (atContext s (live.slot a.start.key))+9 ≤ s.nr 56)
    (childGraph : child.G = (eraseFromPiece b.checkpoint id).live)
    (stored : StoredChild regs (atContext t (mounted.nr 1)) child.machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead mounted+j.val) =
      if j.val = 8 then nextPC else mounted.nr (childMetadataRegisters[j.val]'j.isLt))
    (book : SchedulerLedgerContents t
      (Function.update live.rows (mounted.nr 1) (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge b.checkpoint.parent))) nextNodes) :
    SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge b.start.key id)) t := by
  let saved := {mounted with nr := Function.update mounted.nr 54 nextPC}
  have different (a : PieceBatch) (ha : a ∈ batches) (ne : a.start.key ≠ b.start.key) :
      live.slot a.start.key ≠ mounted.nr 1 := by
    rw [selected]
    intro collision
    exact ne (congrArg (fun p : PieceBatch => p.start.key) (List.inj_on_of_nodup_map live.slots ha member collision))
  have head (k : ℕ) : metadataHead (atContext mounted k) = metadataHead (atContext s k) := by
    simp [metadataHead,atContext,metadataReg]
  refine live.erase b member id child saved nextNodes _ (by rw [selected]; rfl) book ?_
    ((callback.control 2 (by decide)).trans width) ((callback.control 56 (by decide)).trans offset)
    ((callback.control 59 (by decide)).trans next) childGraph (by rwa [selected] at stored) ?_ ?_ ?_
  · intro k
    rw [callback.directory]
    simp only [pieceContextAddress,pieceDirectoryAddress,width,offset]
    exact (high _ (mountedEdit_ledger_address_outside_io (by omega))).trans (live.directory k)
  · intro a ha ne
    have bounds := live.allocated a ha
    have view : contextBankView mounted.nm (s.nr 56) (s.nr 2) (live.slot a.start.key) =
        contextBankView s.nm (s.nr 56) (s.nr 2) (live.slot a.start.key) := by
      funext i
      apply high
      have base : s.nr 56 ≤ contextAddress (s.nr 2) 0 (s.nr 56+i) := mountedEdit_ledger_address_outside_io (by omega)
      simp only [contextBankView,contextAddress] at base ⊢
      omega
    exact callback.saved_child ((live.children a ha).preserve_bank offset width view (by rw [real]))
      (by rw [width]; exact bounds.2.trans_le live.nextFits) (by omega) (different a ha ne)
  · intro j
    have place : metadataHead (atContext t (live.slot b.start.key)) = metadataHead mounted := by
      simp [metadataHead,atContext,callback.control 57 (by decide),selected]
    rw [place,metadata]
    fin_cases j <;> simp [saved,childMetadataRegisters]
  · intro a ha ne j
    obtain ⟨above,below⟩ := metadataSpace a ha
    have keep := callback.metadata (different a ha ne) (by rwa [head]) (by rwa [head,offset]) j
    rw [head] at keep
    exact keep.trans ((oldMetadata a ha j).trans (live.metadata a ha j))

set_option linter.defProp false in
private abbrev schedulerReplay_mountErase := @scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.2.2.2.2

private theorem SchedulerPrivateVisit.count
    {P : OnlineProgram} {slots decomposition piece n m T mounted callback lo hi slot ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {tapes full : Fin (slots+1) → BucketTape}
    (yields seen : Fin (slots+1) → ℕ) (stream : unreadActivationTapes full seen = tapes)
    (visit : SchedulerPrivateVisit (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,tapes)).1)
      mounted callback lo hi slot ticks)
    (rootOutside : decomposition < lo ∨ hi ≤ decomposition) (pieceOutside : piece < lo ∨ hi ≤ piece)
    (callbackAt : callback = decomposition ∨ callback = piece) (fits : slot < slots+1) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
      (monitorScheduler slots decomposition piece advance) full
    let selected : Fin (slots+1) := ⟨slot,fits⟩
    let before := (monitor^[mounted] ((s,yields),seen)).1.2
    (monitor^[visit.index+1] ((s,yields),seen)).1.2 = Function.update before selected (before selected+1) := by
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let routed := bernsteinRoutedStep slots P n m T ε G S
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece advance) full
  let p := monitor^[mounted] ((s,yields),seen)
  let selected : Fin (slots+1) := ⟨slot,fits⟩
  let relative := visit.index-mounted
  have base : routed^[mounted] (s,tapes) = (p.1.1,unreadActivationTapes full p.2) := by
    rw [← stream]
    have visible := routedReadRun_tape_view (schedulerDrawStates P) advance
      (schedulerActiveSlot slots) full s seen mounted
    have physical := schedulerMonitor_physical slots decomposition piece P n m T ε G S full s yields seen mounted
    dsimp only at visible physical
    rw [← physical] at visible
    exact visible
  have atTick (i : ℕ) : (routed^[i] (p.1.1,unreadActivationTapes full p.2)).1 =
      (routed^[i+mounted] (s,tapes)).1 := by
    rw [Function.iterate_add_apply,base]
  have exactTime : relative+mounted = visit.index := by
    have bound := visit.afterMount
    dsimp [relative]
    omega
  have measured := schedulerMonitor_compiled_yield slots decomposition piece P n m T ε G S full p.1.1 p.1.2 p.2
    relative lo hi selected rootOutside pieceOutside
  dsimp only at measured ⊢
  have count := measured (by
      intro i within
      change lo ≤ (routed^[i] (p.1.1,unreadActivationTapes full p.2)).1.machine.pc ∧
        (routed^[i] (p.1.1,unreadActivationTapes full p.2)).1.machine.pc < hi
      rw [atTick]
      exact visit.nativeWindow (i+mounted) (by omega) (by omega))
    (by
      let u := (routed^[relative] (p.1.1,unreadActivationTapes full p.2)).1
      change u.machine.pc = decomposition ∨ u.machine.pc = piece
      have port : u.machine.pc = callback := by
        change (routed^[relative] (p.1.1,unreadActivationTapes full p.2)).1.machine.pc = _
        rw [atTick,exactTime]
        exact visit.callbackPC
      rwa [port])
    (by
      change schedulerActiveSlot slots (routed^[relative] (p.1.1,unreadActivationTapes full p.2)).1 = selected
      rw [atTick,exactTime]
      have active : (routed^[visit.index] (s,tapes)).1.machine.nr 1 = slot := visit.callbackSlot
      simp [schedulerActiveSlot,active,selected,show slot ≤ slots by omega])
  change (monitor^[relative+1] p).1.2 = _ at count
  have steps : relative+1+mounted = visit.index+1 := by omega
  rw [show visit.index+1 = relative+1+mounted from steps.symm,Function.iterate_add_apply]
  exact count

private theorem schedulerReplay_commitMounted (lead tail child parkPre parkPost : OnlineProgram) (regs : List (Bool × ℕ))
    (callback dispatch slots ledgerSlots rowCap n m T cT childPC bits floor : ℕ) (ε η : ℝ) (G initial rows : Graph)
    (S virtualStrategy : Strategy) (ω virtualTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (parents : List ℕ)
    (scan : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (key prefixTicks : ℕ)
    (ready : SchedulerPassInvariant regs dispatch childPC bits 1 floor rows scan (edit::rest) s)
    (liveEdit : (∃ id, edit = .eraseEdge key id) ∨ ∃ parents edges, edit = .create key parents edges)
    (unmarked : scan.ranks key = 0) (rootFits : 1 < 2^bits)
    (layout : compiledSchedulerChild lead callback child tail = parkPre ++
      (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) dispatch).map .core ++ parkPost)
    (callbackAddress : parkPre.length = callback)
    (registryExtra : InteractionState → ∀ t : ArithmeticState, SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t → Prop) :
    let P := compiledSchedulerChild lead callback child tail
    let mounted := (onlineStep P n m 0 T ε G false S ω)^[prefixTicks] s
    let advance z x := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun z => popActivationTape (schedulerActiveSlot slots z))
    SchedulerMountedEdit bits floor rows rest s mounted prefixTicks →
    mounted.machine.pc = schedulerChildEntry lead.length child ch.machine.pc →
    ch.machine = activeChildState mounted.machine ch.machine.pc →
    ChildInputArrays mounted.machine parents.length initial.length η initial ch.message →
    ChildLogConfigured mounted.machine →
    tapes (schedulerActiveSlot slots mounted) = (fun i => virtualTape (ch.history.2.2.length+i)) →
    (∃ i, ch.outputs.length <
      ((onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[i] ch).outputs.length) →
    (∀ ticks, let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[ticks] ch
      v.done = false → v.machine.halted = false → child[v.machine.pc]? = some .yield →
      v.outputs = ch.outputs → (readOutput v.machine).length ≤ rowCap ∧
        RegistersSupported regs (pausedYield child parents.length initial.length 0 cT η initial true virtualTape v).machine ∧
        ∀ i (hi : i < (readOutput v.machine).length), let e := (readOutput v.machine)[i]'hi
          e.u < parents.length ∧ e.v < parents.length) →
    SchedulerLedgerContents mounted.machine row nodes →
    row (mounted.machine.nr 1) = (fun i => (readOutput ch.machine)[i]?.bind (projectLedgerEdge parents)) →
    mounted.machine.nr 37 = ch.machine.nm 0 → ch.machine.nm 0 ≤ rowCap →
    mounted.machine.nr 40 = mounted.machine.nr 38 → rowCap ≤ 2^bits →
    mounted.machine.nr 1 < mounted.machine.nr 59 → mounted.machine.nr 59 ≤ 2^bits → mounted.machine.nr 1 < ledgerSlots →
    (∀ ctx i, (row ctx i).isSome = true → ctx < ledgerSlots ∧ i < rowCap) →
    ChildArray mounted.machine.nm (mounted.machine.nr 19+4) parents.length parents →
    mounted.machine.nr 19+4+parents.length ≤ floor →
    (mounted.machine.nr 19+4+parents.length ≤ metadataHead mounted.machine ∨
      metadataHead mounted.machine+9 ≤ mounted.machine.nr 19+4) →
    metadataHead mounted.machine+9 ≤ floor →
    3*(ledgerSlots*rowCap+1) < mounted.machine.nr 19+4 → 3*(ledgerSlots*rowCap+1) < metadataHead mounted.machine →
    (∀ (t : ArithmeticState) (k : ℕ) (nextNodes : ℕ → List ℕ),
      let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[k] ch
      let paused := pausedYield child parents.length initial.length 0 cT η initial true virtualTape v
      let nextPC := schedulerChildEntry lead.length child (v.machine.pc+1)
      v.done = false → v.machine.halted = false → child[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      paused.G = ch.G →
      StoredChild regs (atContext t (mounted.machine.nr 1)) paused.machine →
      SchedulerLedgerContents t
        (Function.update row (mounted.machine.nr 1)
          (fun i => (readOutput paused.machine)[i]?.bind (projectLedgerEdge parents))) nextNodes →
      (∀ j : Fin 9, t.nm (metadataHead mounted.machine+j.val) =
        if j.val = 8 then nextPC else mounted.machine.nr (childMetadataRegisters[j.val]'j.isLt)) →
      SchedulerPrivateCommitFrame ledgerSlots rowCap mounted.machine t →
      ∃ r : SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t, registryExtra paused t r) →
    ∃ (k ticks : ℕ) (stores : List (Bool × ℕ)),
      let v := (onlineStep child parents.length initial.length 0 cT η initial true virtualStrategy virtualTape)^[k] ch
      let paused := pausedYield child parents.length initial.length 0 cT η initial true virtualTape v
      let t := (routed^[ticks] (s,tapes)).1
      let gap := max (ch.machine.nm 0) (v.machine.nm 0)-min (ch.machine.nm 0) (v.machine.nm 0)
      let r := 28*bits+197
      let b := 1+(bits+4)*(11+4*(bits+4))
      ticks ≤ prefixTicks+(k*(4*bits+18)+2)+(regs.length*(4*bits+11)+24)+
        (12*bits+46+gap*(3+r)+stores.length*(23+2*b+r)) ∧ stores.length ≤ k ∧
      (∃ ready : SchedulerPassInvariant regs dispatch childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t,
        registryExtra paused t.machine (by
          have same : (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit := by
            rcases liveEdit with ⟨i,rfl⟩ | ⟨labels,edges,rfl⟩ <;> simp [advanceFrameReplay,unmarked]
          exact cast (congrArg (fun batches => SchedulerLiveLedger regs batches t.machine) same) ready.pieces)) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧ v.outputs = ch.outputs ∧
      (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots mounted) (fun i => virtualTape (v.history.2.2.length+i)) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let slot := schedulerActiveSlot slots mounted
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(v.history.2.2.length-ch.history.2.2.length)))) ∧
      Nonempty (SchedulerChildVisit P (fun i => ((routed^[i]) (s,tapes)).1) prefixTicks callback lead.length
        (schedulerChildEntry lead.length child child.length) (mounted.machine.nr 1) ticks
          (schedulerCallbackEnd parkPre.length dispatch regs)) := by
  dsimp only
  intro startup pc view input log stream more check book past oldHeight oldCap logBase cap allocated next slotsFit uniform
    labels arrayRoom arrayAvoid metadataRoom separated metadataOutput makeRegistry
  let P := compiledSchedulerChild lead callback child tail
  let mounted := (onlineStep P n m 0 T ε G false S ω)^[prefixTicks] s
  let advance z x := onlineStep P n m 0 T ε G false S (fun _ => x) z
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun z => popActivationTape (schedulerActiveSlot slots z))
  have running : mounted.done = false := (congrArg InteractionState.done startup.status).trans ready.cursor.running
  obtain ⟨k,childTicks,stores,nextNodes,reached⟩ := schedulerChild_to_dispatch lead tail child parkPre parkPost regs callback
    dispatch slots ledgerSlots rowCap n m T cT ε η G initial S virtualStrategy ω virtualTape mounted ch tapes row nodes parents layout
    callbackAddress pc view input log running stream more check book past oldHeight oldCap logBase (by rwa [startup.width])
    ⟨startup.active,allocated⟩ (by rwa [startup.width]) slotsFit uniform (by rw [startup.width]; exact startup.stride)
    labels (by rwa [startup.floorAt]) arrayAvoid (by rwa [startup.floorAt]) separated metadataOutput
  dsimp only at reached
  obtain ⟨cost,storeBound,returned,alive,stillRunning,root,stride,clock,outputs,graph,_,vRunning,vLive,fetch,earlier,_,childGraph,parked,ledger,
    metadata,commit,unread,counters,visit⟩ := reached
  have quiet : mounted.history.2.2 = s.history.2.2 := by
    have same := congrArg (fun q : InteractionState => q.history.2.2) startup.status
    exact same
  have oldOutput : mounted.outputs = s.outputs := by
    have same := congrArg InteractionState.outputs startup.status
    exact same
  have oldGraph : mounted.G = s.G := by
    have same := congrArg InteractionState.G startup.status
    exact same
  have oldWork : mounted.work = s.work+prefixTicks := congrArg InteractionState.work startup.status
  have replay : routed^[prefixTicks] (s,tapes) = (mounted,tapes) :=
    schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω prefixTicks quiet
  have joined : routed^[childTicks+prefixTicks] (s,tapes) = routed^[childTicks] (mounted,tapes) := by
    rw [Function.iterate_add_apply routed childTicks prefixTicks]
    exact congrArg (routed^[childTicks]) replay
  refine ⟨k,childTicks+prefixTicks,stores,?_⟩
  rw [joined]
  refine ⟨?_,storeBound,?_,?_,outputs.trans oldOutput,
    graph.trans oldGraph,vRunning,vLive,fetch,earlier,unread,?_,?_⟩
  · rw [startup.width] at cost
    omega
  · obtain ⟨registry,additional⟩ := makeRegistry _ _ _ vRunning vLive fetch earlier childGraph parked ledger metadata commit
    refine ⟨ready.rejoin_child_callback key liveEdit unmarked rootFits startup.active startup.width startup.floorAt startup.stride
      startup.rootNat startup.rootReal startup.marks startup.remaining startup.cursor returned alive stillRunning root stride
       (fun j present => commit.control j ((by decide : ([2,19,28,38,41,56,57,58,59,60,61] : List ℕ).Sublist
         [2,19,28,38,41,56,57,58,59,60,61,63]).subset present)) commit.others commit.coordinator registry,?_⟩
    have same : (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit := by
      rcases liveEdit with ⟨i,rfl⟩ | ⟨labels,edges,rfl⟩ <;> simp [advanceFrameReplay,unmarked]
    let castType := congrArg (fun batches => SchedulerLiveLedger regs batches (routed^[childTicks] (mounted,tapes)).1.machine) same
    change registryExtra _ _ (cast castType (cast castType.symm registry))
    simpa only [cast_cast,cast_eq] using additional
  · have elapsed : (routed^[childTicks] (mounted,tapes)).1.work = mounted.work+childTicks := clock
    rw [elapsed,oldWork]
    omega
  · intro full seen start
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
    have admin := schedulerCounter_of_no_draw slots P n m T ε G S s full seen ω prefixTicks quiet
    rw [Function.iterate_add_apply counter childTicks prefixTicks,admin]
    exact counters full seen start
  · obtain ⟨time,inside,reachedAt,selectedAt,window,callbackWindow⟩ := visit
    have enters (k : ℕ) : routed^[k+prefixTicks] (s,tapes) = routed^[k] (mounted,tapes) := by
      rw [Function.iterate_add_apply routed k prefixTicks,replay]
    refine ⟨⟨⟨time+prefixTicks,by omega,by omega,by rwa [enters],by rwa [enters],?_⟩,
      by rw [replay],?_⟩⟩
    · intro i afterMount beforeVisit
      let k := i-prefixTicks
      have timeAt : i = k+prefixTicks := by dsimp [k]; omega
      rw [timeAt,enters]
      exact window k (by omega)
    · intro i afterVisit beforeReturn
      let k := i-prefixTicks
      change time+prefixTicks ≤ i at afterVisit
      change i < childTicks+prefixTicks at beforeReturn
      have timeAt : i = k+prefixTicks := by dsimp [k]; omega
      rw [timeAt,enters]
      obtain ⟨lower,upper,quietLater,forward⟩ := callbackWindow k (by dsimp [k]; omega) (by dsimp [k]; omega)
      refine ⟨lower,upper,quietLater,?_⟩
      change callback < (routed^[childTicks+prefixTicks] (s,tapes)).1.machine.pc → time+prefixTicks < k+prefixTicks → _
      rw [joined]
      exact fun moved later => forward moved (Nat.lt_of_add_lt_add_right later)

private theorem birth_transport_buffers {regs : List (Bool × ℕ)} {a b : List PieceBatch}
    {t : ArithmeticState} (same : a = b) (ledger : SchedulerLiveLedger regs a t) :
    (cast (congrArg (fun batches => SchedulerLiveLedger regs batches t) same) ledger).buffers = ledger.buffers := by
  cases same
  rfl

set_option maxHeartbeats 800000 in
private theorem schedulerReplay_liveBirth (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (callback publish erase childPC bits floor slots ledgerSlots rowCap n m T strength : ℕ)
    (ε η : ℝ) (G rows edges : Graph) (S virtualStrategy : Strategy) (ω virtualTape : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (scan : FrameScanState)
    (key : ℕ) (parents : List ℕ) (rest : List PieceEdit) (B : ResourceBounds)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (ranks : scan.ranks = fun k => lastRemovalRank k (.create key parents edges::rest))
    (survives : .remove key ∉ rest) (fresh : ∀ b ∈ scan.batches, b.start.key ≠ key)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arena : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (positive : 2 ≤ s.machine.nr 59) (slotFit : s.machine.nr 59 < ledgerSlots) (tapeFit : s.machine.nr 59 < slots+1)
    (nextFit : s.machine.nr 59+1 ≤ 2^bits) (rootFits : 1 < 2^bits)
    (freshNat : contextBankView s.machine.nm floor bits (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm floor bits (s.machine.nr 59) = fun _ => 0)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (cap : rowCap ≤ 2^bits) (birthRows : edges.length ≤ rowCap)
    (oldRows : ∀ b ∈ scan.batches, (readOutput (ready.pieces.paused b.start.key).machine).length ≤ rowCap)
    (privateTape : tapes ⟨s.machine.nr 59,tapeFit⟩ = virtualTape)
    (separated : 3*(ledgerSlots*rowCap+1) < s.machine.nr 58)
    (metaNew : 3*(ledgerSlots*rowCap+1) < metadataHead (atContext s.machine (s.machine.nr 59)) ∧
      metadataHead (atContext s.machine (s.machine.nr 59))+9 ≤ s.machine.nr 58)
    (metaOld : ∀ b ∈ scan.batches,
      3*(ledgerSlots*rowCap+1) < metadataHead (atContext s.machine (ready.pieces.slot b.start.key)) ∧
      metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ s.machine.nr 58) :
    let child : OnlineProgram := configurableAdditiveProgram 2000 2001
    let P : OnlineProgram := compiledSchedulerChild lead callback child tail
    let advance (z : InteractionState) (x : ℝ) := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun z => popActivationTape (schedulerActiveSlot slots z))
    let header := (onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s
    let batch := initialPieceBatch (newPiece key parents edges)
    P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birthPre.length).map .core ++ replayPost →
    P = birthPre ++ schedulerBirthLaunchCode birthPre.length lead.length regs ++ birthPost →
    P = parkPre ++ (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core ++ parkPost →
    parkPre.length = callback → RegistersSupported regs (activeChildState header.machine 0) →
    header.machine.rr 62 = (10000*strength : ℕ) →
    (let ticks := schedulerLiveBirthMountTicks bits regs.length parents.length edges.length
      let mounted := (routed^[ticks] (s,tapes)).1
      mounted.machine.pc = lead.length → mounted.done = false → mounted.machine.halted = false →
      mounted.machine.nr 1 = s.machine.nr 59 → ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]) →
      Successful (RAMImplementation.sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true virtualStrategy
        (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
          η*initialMaxDegree parents.length edges) virtualTape) →
    ∃ (virtualTicks ticks : ℕ), let t : InteractionState := (routed^[ticks] (s,tapes)).1
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest t,
        t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
          ticks ≤ schedulerLiveBirthTickLimit bits regs.length parents.length edges.length virtualTicks ∧
          Nonempty (SchedulerSamplerCheckpoint strength η batch virtualStrategy virtualTape (next.pieces.paused key)) ∧
          next.pieces.slot key = s.machine.nr 59 ∧ t.machine.nr 59 = s.machine.nr 59+1 ∧
          (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other ∧
            next.pieces.paused other = ready.pieces.paused other) ∧
          (next.pieces.paused key).work = virtualTicks+1 ∧ (next.pieces.paused key).outputs.length = 1 ∧
          (routed^[ticks] (s,tapes)).2 = Function.update tapes ⟨s.machine.nr 59,tapeFit⟩
            (fun i => virtualTape ((next.pieces.paused key).history.2.2.length+i)) ∧
          Successful (RAMImplementation.sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true
            virtualStrategy (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
              η*initialMaxDegree parents.length edges) virtualTape ∧
          SchedulerPrivateTransition s.machine t.machine (s.machine.nr 59) ∧
          SchedulerPrivateArrays (3*(ledgerSlots*rowCap+1)) (s.machine.nr 58) (s.machine.nr 59) s.machine t.machine
            (childInputCells parents.length edges.length) ∧
          (∀ (full : Fin (slots+1) → BucketTape) (seen : Fin (slots+1) → ℕ), unreadActivationTapes full seen = tapes →
            let slot := (⟨s.machine.nr 59,tapeFit⟩ : Fin (slots+1))
            let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
            counter^[ticks] (s,seen) =
              (t,Function.update seen slot (seen slot+(next.pieces.paused key).history.2.2.length))) ∧
        Nonempty (SchedulerChildVisit P (fun (i : ℕ) => ((routed^[i]) (s,tapes)).1)
          (schedulerLiveBirthMountTicks bits regs.length parents.length edges.length)
          callback lead.length (schedulerChildEntry lead.length child child.length) (s.machine.nr 59) ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs)) ∧
        SchedulerParkedBirthInput child lead.length (s.machine.nr 58)
          (s.machine.nr 58+childInputCells parents.length edges.length) η parents edges
          (next.pieces.paused key) (next.pieces.buffers key) := by
  dsimp only [schedulerLiveBirthTickLimit,schedulerLiveBirthMountTicks]
  intro replayLayout birthLayout parkLayout call supportedHeader strengthHeader atBirth
  let child := configurableAdditiveProgram 2000 2001
  let P := compiledSchedulerChild lead callback child tail
  let routed := optionalSchedulerDraw (schedulerDrawStates P)
    (fun z x => onlineStep P n m 0 T ε G false S (fun _ => x) z)
    (fun z => popActivationTape (schedulerActiveSlot slots z))
  let edit := PieceEdit.create key parents edges
  let batch := initialPieceBatch (newPiece key parents edges)
  let ch := supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0 ({G := edges} : InteractionState))
  let prefixTicks := 4*bits+48+(((regs.length+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents.length+26*edges.length+43)))
  let q := (onlineStep P n m 0 T ε G false S ω)^[prefixTicks] s
  have liveEdit : (∃ id, edit = .eraseEdge key id) ∨ ∃ parents' edges', edit = .create key parents' edges' :=
    Or.inr ⟨parents,edges,rfl⟩
  obtain ⟨unmarked,clear⟩ := schedulerReplay_live_unmarked ready key liveEdit ranks survives
  have rowBounds := ready.pieces.rows_bound ledgerSlots rowCap (Nat.le_of_lt slotFit) oldRows
  have count := ready.pieces.ledger.count_le ledgerSlots rowCap rowBounds
  have header := schedulerReplay_mountBirth P replayPre replayPost birthPre birthPost publish erase lead.length childPC bits floor
    n m T regs ε G S ω rows scan key parents edges rest s replayLayout birthLayout ready clear arena positive (by omega)
    freshNat freshReal supportedHeader (10000*strength : ℕ) strengthHeader seed logBase logStride rootStride rootFits (by omega)
  dsimp only at header
  obtain ⟨status,pc,qAlive,machine,arrays,log,logCursor,selected,width,allocated,height,_,_,baseAdvance,labels,arrayRoom,arrayBase,
    ledger,control,directory,_,banks,low,mounted,strengthAtMount,inputBlock⟩ := header
  have qRunning : q.done = false := (congrArg InteractionState.done status).trans ready.cursor.running
  have quiet : q.history.2.2 = s.history.2.2 := by
    have same := congrArg (fun z : InteractionState => z.history.2.2) status
    exact same
  have routedMount : routed^[prefixTicks] (s,tapes) = (q,tapes) :=
    schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω prefixTicks quiet
  let boot := (routed^[prefixTicks] (s,tapes)).1
  have entered : boot = q := congrArg Prod.fst routedMount
  have success : boot.machine.pc = lead.length → boot.done = false → boot.machine.halted = false →
      boot.machine.nr 1 = s.machine.nr 59 → ChildInputArrays boot.machine parents.length edges.length η edges ([],[]) →
      Successful (RAMImplementation.sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true virtualStrategy
        (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
          η*initialMaxDegree parents.length edges) virtualTape := atBirth
  rw [entered] at success
  have successful := success pc qRunning qAlive selected (by rwa [tolerance] at arrays)
  have chView : ch.machine = activeChildState q.machine ch.machine.pc := by
    rw [show ch.machine.pc = 0 from rfl,machine]
    have zero : Function.update (fun _ : ℕ => (0 : ℝ)) 2001 0 = fun _ => 0 := by
      funext i
      simp [Function.update_apply]
    simp only [ch,supplyRealParameter,zero]
  have occupied : (ready.pieces.rows (s.machine.nr 59)) = fun _ => none := by
    funext i
    apply ready.pieces.inactive
    intro b member equal
    have fit := (ready.pieces.allocated b member).2
    omega
  have empty : ready.pieces.rows (q.machine.nr 1) = fun i => (readOutput ch.machine)[i]?.bind (projectLedgerEdge parents) := by
    rw [selected,occupied]
    funext i
    simp [ch,supplyRealParameter,readOutput]
  have smallRows := ready.pieces.rows_bound ledgerSlots rowCap (by omega) oldRows
  have readyRun := schedulerSampler_activation_ready strength rowCap η batch virtualStrategy virtualTape B 0 ch regs
    tracked (by
      refine ⟨fun _ _ => rfl,?_⟩
      intro i missing
      have notSeed : i ≠ 2000 := by intro eq; subst i; exact missing seed
      simp [ch,supplyRealParameter,Function.update_of_ne notSeed]) rfl rfl rfl rfl birthRows rfl successful
  have head : metadataHead q.machine = metadataHead (atContext s.machine (s.machine.nr 59)) := by
    have register : q.machine.nr 57 = s.machine.nr 57 := control 57 (by decide)
    have chosen : q.machine.nr 1 = s.machine.nr 59 := selected
    change q.machine.nr 57 + 9*q.machine.nr 1 = s.machine.nr 57 + 9*s.machine.nr 59
    rw [register,chosen]
  have birthSlot : schedulerActiveSlot slots q = ⟨s.machine.nr 59,tapeFit⟩ := by
    have chosen : q.machine.nr 1 = s.machine.nr 59 := selected
    simp only [schedulerActiveSlot,chosen,tapeFit,dif_pos]
  have arrayStart : s.machine.nr 58 ≤ q.machine.nr 19 := arrayBase
  have privateStream : tapes (schedulerActiveSlot slots q) =
      fun i => virtualTape (ch.history.2.2.length+i) := by
    rw [birthSlot]
    simpa only [show ch.history.2.2.length = 0 from rfl,Nat.zero_add] using privateTape
  let extra (paused : InteractionState) (t : ArithmeticState) (r : SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t) :=
    r.paused key = paused ∧ Nonempty (SchedulerSamplerCheckpoint strength η batch virtualStrategy virtualTape (r.paused key)) ∧
    r.slot key = s.machine.nr 59 ∧ t.nr 59 = s.machine.nr 59+1 ∧
      (∀ other, other ≠ key → r.slot other = ready.pieces.slot other ∧ r.paused other = ready.pieces.paused other) ∧
      SchedulerPrivateTransition s.machine t (s.machine.nr 59) ∧
      SchedulerPrivateArrays (3*(ledgerSlots*rowCap+1)) (s.machine.nr 58) (s.machine.nr 59) s.machine t
        (childInputCells parents.length edges.length) ∧
      SchedulerParkedBirthInput child lead.length (s.machine.nr 58)
        (s.machine.nr 58+childInputCells parents.length edges.length) η parents edges
        (r.paused key) (r.buffers key)
  obtain ⟨k,ticks,stores,done⟩ := schedulerReplay_commitMounted lead tail child parkPre parkPost regs callback replayPre.length
    slots ledgerSlots rowCap n m T edges.length childPC bits floor ε η G edges rows S virtualStrategy ω virtualTape s ch tapes
    ready.pieces.rows (Function.update ready.pieces.nodes (s.machine.nr 59) []) parents scan edit rest key prefixTicks
    ready liveEdit unmarked rootFits parkLayout call extra mounted (by simpa [ch,supplyRealParameter,schedulerChildEntry] using pc)
    chView (by rwa [tolerance] at arrays) log privateStream
    readyRun.1 readyRun.2 ledger empty height (Nat.zero_le _) logCursor cap (by rw [allocated,selected]; omega)
    (by rwa [allocated]) (by rwa [selected]) smallRows labels arrayRoom (Or.inr (by
      change metadataHead q.machine+9 ≤ q.machine.nr 19+4
      rw [head]
      exact metaNew.2.trans (arrayStart.trans (Nat.le_add_right _ _))))
    (by rw [head]; exact metaNew.2.trans (by omega))
    (by change 3*(ledgerSlots*rowCap+1) < q.machine.nr 19+4; omega)
    (by rw [head]; exact metaNew.1) (by
      dsimp only
      intro t tick nodes active alive fetch _ current stored book metadata frame
      have memLow (b : PieceBatch) (hb : b ∈ scan.batches) (j : Fin 9) :=
        (low (metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+j.val)
          (by have := (metaOld b hb).2; have := j.isLt; omega)).1
      let updated := ready.pieces.commit_birth key parents edges _ _ nodes frame selected positive allocated
        (by rwa [width]) fresh (width.trans ready.cursor.width.symm)
        (mounted.floorAt.trans ready.cursor.offset.symm) (control 57 (by decide)) directory
        (fun ctx hc hp different i => by
          simpa only [ready.cursor.width,ready.cursor.offset] using banks ctx (by rwa [width] at hc) hp
            (by rwa [selected] at different) i)
        memLow (fun b hb => ⟨(metaOld b hb).1,(metaOld b hb).2.trans (by rw [ready.cursor.offset]; omega)⟩)
        current stored metadata book
      have sampled := samplerActivation_parkedCheckpoint strength η batch virtualStrategy virtualTape 0 tick ch rfl active alive fetch
      let v := (onlineStep child parents.length edges.length 0 edges.length η edges true virtualStrategy virtualTape)^[tick] ch
      let saved := pausedYield child parents.length edges.length 0 edges.length η edges true virtualTape v
      have pauses : updated.paused = Function.update ready.pieces.paused key saved := rfl
      have slotsAt : updated.slot = Function.update ready.pieces.slot key (s.machine.nr 59) := rfl
      have freshPaused : updated.paused key = saved := by rw [pauses,Function.update_self]
      have calibrated : SchedulerCalibrationFrame s.machine q.machine :=
        ⟨control 38 (by decide),control 61 (by decide),strengthAtMount⟩
      have frameAt : SchedulerPrivateCommitFrame ledgerSlots rowCap q.machine t := frame
      have chosen : q.machine.nr 1 = s.machine.nr 59 := selected
      have offset : q.machine.nr 56 = s.machine.nr 56 := mounted.floorAt.trans ready.cursor.offset.symm
      have baseAt : q.machine.nr 58 = s.machine.nr 58+childInputCells parents.length edges.length := baseAdvance
      have belowBase : ∀ i < s.machine.nr 58, q.machine.nm i = s.machine.nm i ∧ q.machine.rm i = s.machine.rm i := low
      refine ⟨updated,freshPaused,?_,?_,(frameAt.control 59 (by decide)).trans allocated,?_,?_,?_,?_⟩
      · rw [freshPaused]
        exact sampled
      · rw [slotsAt,Function.update_self]
      · intro other different
        rw [slotsAt,pauses,Function.update_of_ne different,Function.update_of_ne different]
        exact ⟨rfl,rfl⟩
      · apply SchedulerPrivateTransition.of_commit frameAt chosen (width.trans ready.cursor.width.symm) offset
        intro ctx fit liveContext other i
        have within : ctx < 2^bits := ready.cursor.width ▸ fit
        simpa only [ready.cursor.width,ready.cursor.offset] using banks ctx within liveContext other i
      · exact SchedulerPrivateArrays.of_commit (upper := s.machine.nr 58)
          (allocation := childInputCells parents.length edges.length) frameAt chosen offset
          (control 57 (by decide)) (control 41 (by decide)) (control 63 (by decide)) baseAt belowBase calibrated
      · let buffer := updated.buffers key
        let nextPC := schedulerChildEntry lead.length child (v.machine.pc+1)
        have registers : buffer.nr = Function.update (Function.update q.machine.nr 54 nextPC) 56 (t.nr 56) := by
          change Function.update
            (Function.update ready.pieces.buffers key {q.machine with nr := Function.update q.machine.nr 54 nextPC}
              key).nr 56 (t.nr 56) = _
          rw [Function.update_self]
        have same (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 24) : buffer.nr j = q.machine.nr j := by
          rw [registers,Function.update_of_ne (by omega : j ≠ 56),Function.update_of_ne (by omega : j ≠ 54)]
        have bound : buffer.nr 56 = q.machine.nr 56 := by
          rw [registers,Function.update_self]
          exact frameAt.control 56 (by decide)
        have space : s.machine.nr 58+childInputCells parents.length edges.length ≤ q.machine.nr 56 := by
          rw [mounted.floorAt]
          exact arena
        have cell (i : ℕ) (lo : s.machine.nr 58 ≤ i)
            (hi : i < s.machine.nr 58+childInputCells parents.length edges.length) :
            buffer.nm i = q.machine.nm i ∧ buffer.rm i = q.machine.rm i := by
          have outside : metadataHead q.machine+9 ≤ i := by
            rw [head]
            exact metaNew.2.trans lo
          exact frameAt.arrays i (separated.trans_le lo) (hi.trans_le space) (Or.inr outside)
        have loaded : ChildInputArrays q.machine parents.length edges.length η edges ([],[]) := by
          simpa only [tolerance] using arrays
        have storedInput := loaded.preserve_cells (t := buffer) (fun j bounds => same j bounds.1 bounds.2) bound
          (fun j lo hi i lower upper =>
            (cell i ((inputBlock.arrays j lo hi).1.trans lower)
              (upper.trans_le (inputBlock.arrays j lo hi).2)).1)
          (fun j lo hi i lower upper =>
            (cell i ((inputBlock.arrays j lo hi).1.trans lower)
              (upper.trans_le (inputBlock.arrays j lo hi).2)).2)
        have labelArray : ChildArray buffer.nm (buffer.nr 19+4) parents.length parents := by
          rw [same 19 (by decide) (by decide)]
          refine ⟨labels.length_eq,?_⟩
          intro i inside
          have lo : s.machine.nr 58 ≤ q.machine.nr 19 := (inputBlock.arrays 19 (by decide) (by decide)).1
          have hi : q.machine.nr 19+4+parents.length ≤ s.machine.nr 58+childInputCells parents.length edges.length :=
            inputBlock.labelEnd
          have safeUpper := (Nat.add_lt_add_left inside (q.machine.nr 19+4)).trans_le hi
          exact (cell _ (by omega) safeUpper).1.trans (labels.cells i inside)
        change v.done = false at active
        change v.machine.halted = false at alive
        change child[v.machine.pc]? = some .yield at fetch
        have parkedPC : saved.machine.pc = v.machine.pc+1 := by
          simp [saved,pausedYield,onlineStep,active,alive,fetch,deliver_empty_message]
        have yieldedInside : v.machine.pc < child.length := by
          by_contra! outside
          rw [List.getElem?_eq_none outside] at fetch
          contradiction
        rw [freshPaused]
        refine ⟨storedInput,labelArray,?_,?_,inputBlock.preserve same⟩
        · change buffer.nr 54 = schedulerChildEntry lead.length child saved.machine.pc
          rw [registers,Function.update_of_ne (by decide : 54 ≠ 56),Function.update_self,parkedPC]
        · rw [parkedPC]
          exact yieldedInside)
  obtain ⟨bound,writes,⟨next,extraReady⟩,work,outputs,graph,vRunning,vLive,fetch,prior,stream,observe,visit⟩ := done
  let v := (onlineStep child parents.length edges.length 0 edges.length η edges true virtualStrategy virtualTape)^[k] ch
  let privateOutput := pausedYield child parents.length edges.length 0 edges.length η edges true virtualTape v
  have sameBatches : (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit := by
    simp [edit,advanceFrameReplay,unmarked]
  change extra privateOutput (routed^[ticks] (s,tapes)).1.machine
    (cast (congrArg (fun batches => SchedulerLiveLedger regs batches (routed^[ticks] (s,tapes)).1.machine)
      sameBatches) next.pieces) at extraReady
  dsimp only [extra] at extraReady
  rw [SchedulerLiveLedger.transport_paused sameBatches next.pieces,
    SchedulerLiveLedger.transport_slot sameBatches next.pieces,
    birth_transport_buffers sameBatches next.pieces] at extraReady
  have seen : next.pieces.paused key = privateOutput := by
    exact extraReady.1
  have archive : Nonempty (SchedulerSamplerCheckpoint strength η batch virtualStrategy virtualTape (next.pieces.paused key)) := by
    exact extraReady.2.1
  obtain ⟨checkpoint⟩ := archive
  have g : (next.pieces.paused key).G = batch.checkpoint.live := by
    rw [seen]
    have form := pausedYield_visible_frame (ω := virtualTape) (b := 0) (T := edges.length) (n := parents.length)
      (m := edges.length) (ε := η) (G := edges) (dec := true) vRunning vLive fetch
    exact form.2.1.trans (onlineRun_same_outputs_graph ch k prior)
  obtain ⟨visible⟩ := samplerLifetime_visibleCheckpoint checkpoint rfl rfl g birthRows successful
  have count := visible.output_count_le_birth (by simp [batch,newPiece,initialPieceBatch,PieceBatch.checkpoint])
  have height : v.machine.nm 0 ≤ edges.length := by
    rw [seen] at count
    have running : v.done = false := vRunning
    have live : v.machine.halted = false := vLive
    have stopped : ¬ (v.done = true ∨ v.machine.halted = true) := by simp [running,live]
    have yieldAt : child[v.machine.pc]? = some .yield := fetch
    have memoryAt : privateOutput.machine.nm = v.machine.nm := by
      simp [privateOutput,pausedYield,onlineStep,stopped,yieldAt,deliver_empty_message]
    simpa [batch,newPiece,initialPieceBatch,PieceBatch.checkpoint,readOutput,memoryAt] using count
  have raw : ticks-prefixTicks ≤ (k*(4*bits+18)+2)+(regs.length*(4*bits+11)+24)+
      (12*bits+46+v.machine.nm 0*(3+(28*bits+197))+
        stores.length*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197))) := by
    have normalized : ticks ≤ prefixTicks+(k*(4*bits+18)+2)+(regs.length*(4*bits+11)+24)+
        (12*bits+46+v.machine.nm 0*(3+(28*bits+197))+
          stores.length*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197))) := by
      simpa only [show ch.machine.nm 0 = 0 from rfl,Nat.zero_le,Nat.max_eq_right,Nat.min_eq_left,Nat.sub_zero] using bound
    omega
  have rate := scheduler_child_callback_charge writes raw
  have larger := rate.trans (Nat.mul_le_mul_left _ (show k+v.machine.nm 0+1 ≤ k+edges.length+1 by omega))
  have published := pausedYield_visible_frame (ω := virtualTape) (b := 0) (T := edges.length)
    (n := parents.length) (m := edges.length) (ε := η) (G := edges) (dec := true) vRunning vLive fetch
  have vWork := onlineStep_live_work child parents.length edges.length 0 edges.length η edges true
    virtualStrategy virtualTape ch k vRunning vLive
  have slotAt : next.pieces.slot key = s.machine.nr 59 := by
    exact extraReady.2.2.1
  have nextAt : (routed^[ticks] (s,tapes)).1.machine.nr 59 = s.machine.nr 59+1 := extraReady.2.2.2.1
  have unchanged : ∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other ∧
      next.pieces.paused other = ready.pieces.paused other := by
    exact extraReady.2.2.2.2.1
  refine ⟨k,ticks,next,outputs,graph,work,?_,⟨checkpoint⟩,
    slotAt,nextAt,unchanged,?_,?_,?_,successful,extraReady.2.2.2.2.2.1,extraReady.2.2.2.2.2.2.1,
    ?_,?_,extraReady.2.2.2.2.2.2.2⟩
  · change ticks ≤ prefixTicks+768*(regs.length+1)*(bits+1)^2*(k+edges.length+1)
    omega
  · rw [seen,published.2.2.1,vWork]
    simp [ch,supplyRealParameter]
  · rw [seen,published.1,prior]
    simp [ch,supplyRealParameter]
  · have streamAt : (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots q) (fun i => virtualTape (v.history.2.2.length+i)) := stream
    rw [streamAt,birthSlot,seen,published.2.2.2.2]
  · intro full readCounts sameUnread
    have observed := observe full readCounts sameUnread
    have history : privateOutput.history.2.2 = v.history.2.2 := published.2.2.2.2
    rw [seen,history]
    have atSlot : schedulerActiveSlot slots
        ((onlineStep (compiledSchedulerChild lead callback child tail) n m 0 T ε G false S ω)^[prefixTicks] s) =
        ⟨s.machine.nr 59,tapeFit⟩ := birthSlot
    simpa only [atSlot,show ch.history.2.2.length = 0 from rfl,Nat.sub_zero] using observed
  · have chosen : q.machine.nr 1 = s.machine.nr 59 := selected
    have actual : Nonempty (SchedulerChildVisit P (fun i : ℕ => (routed^[i] (s,tapes)).1)
        prefixTicks callback lead.length (schedulerChildEntry lead.length child child.length) (q.machine.nr 1) ticks
        (schedulerCallbackEnd parkPre.length replayPre.length regs)) := visit
    rw [chosen] at actual
    exact actual

private theorem schedulerLedger_transport_buffers {regs : List (Bool × ℕ)}
    {before after : List PieceBatch} {t : ArithmeticState}
    (same : before = after) (ledger : SchedulerLiveLedger regs before t) :
    (cast (congrArg (fun batches => SchedulerLiveLedger regs batches t) same) ledger).buffers =
      ledger.buffers := by
  cases same
  rfl

private theorem scheduler_erase_draw_prefix (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ) :
    s.history.2.2.IsPrefix (((onlineStep P n m 0 T η G true S ω)^[ticks] s).history.2.2) := by
  induction ticks with
  | zero => exact List.prefix_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases mountedEdit_onlineStep_draws P n m 0 T η G true S ω ((onlineStep P n m 0 T η G true S ω)^[k] s) with same|more
    · rwa [same]
    · rw [more]
      exact ih.trans (List.prefix_append _ _)

set_option maxHeartbeats 800000 in

private theorem schedulerReplay_liveErase (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ)
    (callback publish birth childPC bits floor slots ledgerSlots rowCap n m T strength : ℕ)
    (ε η : ℝ) (G rows : Graph) (S virtualStrategy : Strategy) (ω virtualTape : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (scan : FrameScanState)
    (batch : PieceBatch) (id : ℕ) (rest : List PieceEdit) (B : ResourceBounds)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge batch.start.key id::rest) s)
    (ranks : scan.ranks = fun k => lastRemovalRank k (.eraseEdge batch.start.key id::rest))
    (survives : .remove batch.start.key ∉ rest) (member : batch ∈ scan.batches)
    (present : ∃ e ∈ batch.checkpoint.live, e.id = id)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (saved : SchedulerSamplerCheckpoint strength η batch virtualStrategy virtualTape (ready.pieces.paused batch.start.key))
    (strengthPos : 1 ≤ strength) (validBirth : ValidGraph batch.start.parent.length batch.start.live)
    (unitBirth : UnweightedInput batch.start.live) (positiveη : 0 < η) (unitTape : ∀ i, virtualTape i ∈ Set.Ico (0 : ℝ) 1)
    (horizon : (ready.pieces.paused batch.start.key).outputs.length ≤ batch.start.live.length)
    (born : batch.start.live = batch.checkpoint.birth) (parent : batch.start.parent = batch.checkpoint.parent)
    (success : Successful (RAMImplementation.sampledRefreshProgram strength) B batch.start.parent.length batch.start.live.length 0
      batch.start.live.length η batch.start.live true virtualStrategy
      (fun live H => opNorm (laplacian batch.start.parent.length H-laplacian batch.start.parent.length live) ≤
        η*initialMaxDegree batch.start.parent.length batch.start.live) virtualTape)
    (slotFit : s.machine.nr 59 ≤ ledgerSlots) (tapeFit : ready.pieces.slot batch.start.key < slots+1)
    (rootFits : 1 < 2^bits) (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0)
    (logStride : s.machine.nr 41 = 8*2^bits) (rootStride : s.machine.nr 61 = 2*2^bits)
    (cap : rowCap ≤ 2^bits) (birthRows : batch.start.live.length ≤ rowCap)
    (oldRows : ∀ b ∈ scan.batches, (readOutput (ready.pieces.paused b.start.key).machine).length ≤ rowCap)
    (privateTape : tapes ⟨ready.pieces.slot batch.start.key,tapeFit⟩ =
      fun i => virtualTape ((ready.pieces.paused batch.start.key).history.2.2.length+i)) :
    let child : OnlineProgram := configurableAdditiveProgram 2000 2001
    let P : OnlineProgram := compiledSchedulerChild lead callback child tail
    let advance (z : InteractionState) (x : ℝ) := onlineStep P n m 0 T ε G false S (fun _ => x) z
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun z => popActivationTape (schedulerActiveSlot slots z))
    let paused := ready.pieces.paused batch.start.key
    let buffers := ready.pieces.buffers batch.start.key
    let target := schedulerChildEntry lead.length child paused.machine.pc
    let header := (onlineStep P n m 0 T ε G false S ω)^[4*bits+38] s
    let changed : PieceBatch := {batch with erasedRev := id::batch.erasedRev}
    P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erasePre.length birth).map .core ++ replayPost →
    P = erasePre ++ schedulerEraseCode erasePre.length resumePre.length regs ++ erasePost →
    P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost →
    (∀ address ∈ before, address < target) →
    P = parkPre ++ (schedulerParkCode parkPre.length regs).map .core ++
      (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core ++ parkPost →
    parkPre.length = callback → RegistersSupported regs (activeChildState header.machine 0) →
    (∃ old, ChildInputArrays buffers batch.start.parent.length batch.start.live.length η batch.start.live old) →
    buffers.nr 54 = target → buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19 →
    ChildArray buffers.nm (buffers.nr 19+4) batch.start.parent.length batch.start.parent →
    buffers.nr 19+4+batch.start.parent.length ≤ floor → 3*(ledgerSlots*rowCap+1) < buffers.nr 19 →
    (∀ b ∈ scan.batches,
      3*(ledgerSlots*rowCap+1) < metadataHead (atContext s.machine (ready.pieces.slot b.start.key)) ∧
      metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ buffers.nr 19) →
    (∀ j, 17 ≤ j → j ≤ 20 → 3*(ledgerSlots*rowCap+1) < buffers.nr j ∧
      metadataHead (atContext s.machine (ready.pieces.slot batch.start.key))+9 ≤ buffers.nr j) →
    (∀ mount, SchedulerEraseMountTrace P bits regs.length erasePre.length
        (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
        resumePre.length n m T mount (ready.pieces.slot batch.start.key) ε G S ω s →
      let ticks := ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))+(4*bits+38)
      let delivered := (routed^[ticks] (s,tapes)).1
      delivered.machine.pc = resumePre.length → delivered.done = false → delivered.machine.halted = false →
      delivered.machine.nr 1 = ready.pieces.slot batch.start.key →
      ChildInputArrays delivered.machine batch.start.parent.length batch.start.live.length η batch.start.live ([1,id],[]) →
      virtualStrategy paused.history = ([1,id],[])) →
    ∃ (virtualTicks ticks : ℕ), let t : InteractionState := (routed^[ticks] (s,tapes)).1
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.eraseEdge batch.start.key id)) rest t,
        let new := next.pieces.paused batch.start.key
        let gap := max (paused.machine.nm 0) (new.machine.nm 0)-min (paused.machine.nm 0) (new.machine.nm 0)
        t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
        ticks ≤ schedulerLiveEraseTickLimit bits before.length regs.length virtualTicks gap ∧
        new.machine.nm 0+paused.history.2.2.length ≤ paused.machine.nm 0+new.history.2.2.length ∧
        Nonempty (SchedulerSamplerCheckpoint strength η changed virtualStrategy virtualTape new) ∧
        next.pieces.slot = ready.pieces.slot ∧ t.machine.nr 59 = s.machine.nr 59 ∧
        (∀ other, other ≠ batch.start.key → next.pieces.paused other = ready.pieces.paused other) ∧
        new.work = paused.work+(virtualTicks+1) ∧ new.outputs.length = paused.outputs.length+1 ∧
        new.machine.nm 0 ≤ paused.machine.nm 0+virtualTicks ∧
        paused.machine.nm 0 ≤ new.machine.nm 0+2*(virtualTicks+1) ∧
        (routed^[ticks] (s,tapes)).2 = Function.update tapes ⟨ready.pieces.slot batch.start.key,tapeFit⟩
          (fun i => virtualTape (new.history.2.2.length+i)) ∧
        SchedulerPrivateTransition s.machine t.machine (ready.pieces.slot batch.start.key) ∧
        SchedulerPrivateArrays (3*(ledgerSlots*rowCap+1)) ((ready.pieces.buffers batch.start.key).nr 19)
          (ready.pieces.slot batch.start.key) s.machine t.machine ∧
          SchedulerEraseArrayFrame (3*(ledgerSlots*rowCap+1)) ((ready.pieces.buffers batch.start.key).nr 19)
            (ready.pieces.slot batch.start.key) s.machine t.machine ∧
        (∀ (full : Fin (slots+1) → BucketTape) (seen : Fin (slots+1) → ℕ), unreadActivationTapes full seen = tapes →
          let slot := (⟨ready.pieces.slot batch.start.key,tapeFit⟩ : Fin (slots+1))
          let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
          counter^[ticks] (s,seen) =
            (t,Function.update seen slot (seen slot+(new.history.2.2.length-paused.history.2.2.length)))) ∧
        SchedulerParkedEraseInput child lead.length η batch id paused new buffers (next.pieces.buffers batch.start.key) ∧
        (∃ (mount : ℕ), SchedulerEraseMountTrace P bits regs.length erasePre.length
          (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
          resumePre.length n m T mount (ready.pieces.slot batch.start.key) ε G S ω s ∧
          Nonempty (SchedulerChildVisit P (fun (i : ℕ) => ((routed^[i]) (s,tapes)).1) mount callback lead.length
          (schedulerChildEntry lead.length child child.length) (ready.pieces.slot batch.start.key) ticks
          (schedulerCallbackEnd parkPre.length replayPre.length regs))) := by
  dsimp only [schedulerLiveEraseTickLimit]
  intro replayLayout eraseLayout resumeLayout ordered parkLayout call supportedHeader inputLists continuation separatedN
    oldLabels arrayRoom separated metadataReg inputsAbove confirmDelivery
  let child := configurableAdditiveProgram 2000 2001
  let P := compiledSchedulerChild lead callback child tail
  let routed := optionalSchedulerDraw (schedulerDrawStates P)
    (fun z x => onlineStep P n m 0 T ε G false S (fun _ => x) z)
    (fun z => popActivationTape (schedulerActiveSlot slots z))
  let key := batch.start.key
  let edit := PieceEdit.eraseEdge key id
  let paused := ready.pieces.paused key
  let bufferState := ready.pieces.buffers key
  let target := schedulerChildEntry lead.length child paused.machine.pc
  let changed := {batch with erasedRev := id::batch.erasedRev}
  let ch := resumeYield batch.start.parent.length batch.start.live.length 0 batch.start.live.length true paused ([1,id],[])
  let prefixTicks := 4*bits+38+((2*before.length+3)+((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13)))))
  let q := (onlineStep P n m 0 T ε G false S ω)^[prefixTicks] s
  have liveEdit : (∃ delete, edit = .eraseEdge key delete) ∨ ∃ ps es, edit = .create key ps es := Or.inl ⟨id,rfl⟩
  obtain ⟨unmarked,clear⟩ := schedulerReplay_live_unmarked ready key liveEdit ranks survives
  obtain ⟨old,input⟩ := inputLists
  have uniform := ready.pieces.rows_bound ledgerSlots rowCap slotFit oldRows
  have count : s.machine.nm 0 ≤ ledgerSlots*rowCap := ready.pieces.ledger.count_le ledgerSlots rowCap uniform
  have room : bufferState.nr 19+2 ≤ floor := by
    change bufferState.nr 19+4+batch.start.parent.length ≤ floor at arrayRoom
    omega
  have safeOutput : 3*s.machine.nm 0 < bufferState.nr 19 := by
    change 3*(ledgerSlots*rowCap+1) < bufferState.nr 19 at separated
    omega
  obtain ⟨_,pc,_,mountedView,arrays,log,logCursor,height,selected,width,buffer,_,_,ledger,keep,unchanged,real,mounted,
    delivery,strengthAtMount,mountedBases,mountTrace⟩ :=
    schedulerReplay_mountErase P replayPre replayPost erasePre erasePost resumePre resumePost before after target publish birth
      childPC bits floor n m T regs ε η G S ω rows scan batch id rest s replayLayout eraseLayout resumeLayout ordered ready
      member clear supportedHeader bufferState rfl input continuation separatedN room safeOutput logBase logStride rootStride
  have high (i : ℕ) (above : bufferState.nr 19+2 ≤ i) : q.machine.nm i = s.machine.nm i :=
    unchanged i (Or.inr above)
  obtain ⟨childGraph,running,message,_,savedMachine⟩ := schedulerErase_virtual_resume ready.pieces batch member id present horizon
  have nextGraph : ch.G = changed.checkpoint.live := by simpa [changed,PieceBatch.checkpoint] using childGraph
  let deliveryTicks := ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))+(4*bits+38)
  obtain ⟨deliveryPC,deliveryActive,deliveryLive,deliverySlot,deliveryNoDraw,deliveryInput⟩ := delivery
  have deliveryExact := schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω deliveryTicks deliveryNoDraw
  have reply : virtualStrategy paused.history = ([1,id],[]) := by
    apply confirmDelivery prefixTicks mountTrace
    · rwa [deliveryExact]
    · rwa [deliveryExact]
    · rwa [deliveryExact]
    · rwa [deliveryExact]
    · rwa [deliveryExact]
  have nextNative := saved.resume ([1,id],[]) reply
  have readSupport : RegistersSupported regs ch.machine := by rw [savedMachine]; exact (ready.pieces.children batch member).supported
  have time := (resumeYield_no_charge batch.start.parent.length batch.start.live.length 0 batch.start.live.length true paused
    ([1,id],[])).2.2.1
  have readyRun := schedulerSampler_activation_ready strength rowCap η changed virtualStrategy virtualTape B (saved.tick+1) ch regs
    tracked readSupport running (by simpa [changed,PieceBatch.checkpoint,eraseFromPiece] using born)
    (by simpa [changed,PieceBatch.checkpoint,eraseFromPiece] using parent) nextGraph birthRows nextNative success
  have labels : ChildArray q.machine.nm (q.machine.nr 19+4) batch.start.parent.length batch.start.parent := by
    rw [buffer]
    refine ⟨oldLabels.length_eq,fun i hi => ?_⟩
    exact (high _ (by omega)).trans ((congrFun (ready.pieces.bufferBanks batch member).1 _).symm.trans (oldLabels.cells i hi))
  have selectedTape : schedulerActiveSlot slots q = ⟨ready.pieces.slot key,tapeFit⟩ := by
    have chosen : q.machine.nr 1 = ready.pieces.slot key := selected
    have inside : ready.pieces.slot key < slots+1 := tapeFit
    simp only [schedulerActiveSlot,chosen,inside,dif_pos]
  have head : metadataHead q.machine = metadataHead (atContext s.machine (ready.pieces.slot key)) := by
    have register : q.machine.nr 57 = s.machine.nr 57 := keep 57 (by decide)
    have chosen : q.machine.nr 1 = ready.pieces.slot key := selected
    change q.machine.nr 57 + 9*q.machine.nr 1 = s.machine.nr 57 + 9*ready.pieces.slot key
    rw [register,chosen]
  have view : ch.machine = activeChildState q.machine ch.machine.pc := by
    have h : activeChildState q.machine paused.machine.pc = paused.machine := mountedView
    rw [savedMachine]
    exact h.symm
  have streamAt : tapes (schedulerActiveSlot slots q) =
      fun i => virtualTape (ch.history.2.2.length+i) := by
    rw [selectedTape,time]
    exact privateTape
  have heightAt : q.machine.nr 37 = ch.machine.nm 0 := by
    rw [savedMachine]
    exact height
  have oldHeight : ch.machine.nm 0 ≤ rowCap := by
    rw [savedMachine]
    simpa only [readOutput,List.length_map,List.length_range] using oldRows batch member
  have bufferAt : q.machine.nr 19 = bufferState.nr 19 := buffer
  have arrayAt : bufferState.nr 19+4+batch.start.parent.length ≤ floor := arrayRoom
  have lowMeta (b : PieceBatch) (hb : b ∈ scan.batches) :
      metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ bufferState.nr 19 :=
    (metadataReg b hb).2
  have lowRam : bufferState.nr 19+2 ≤ s.machine.nr 56 := room.trans_eq ready.cursor.offset.symm
  let extra (paused : InteractionState) (t : ArithmeticState) (r : SchedulerLiveLedger regs (advancePieceBatches scan.batches edit) t) :=
    r.paused key = paused ∧ Nonempty (SchedulerSamplerCheckpoint strength η changed virtualStrategy virtualTape (r.paused key)) ∧
    r.slot = ready.pieces.slot ∧ t.nr 59 = s.machine.nr 59 ∧
      (∀ other, other ≠ key → r.paused other = ready.pieces.paused other) ∧
      SchedulerPrivateTransition s.machine t (ready.pieces.slot key) ∧
      SchedulerPrivateArrays (3*(ledgerSlots*rowCap+1)) (bufferState.nr 19) (ready.pieces.slot key) s.machine t ∧
      SchedulerEraseArrayFrame (3*(ledgerSlots*rowCap+1)) (bufferState.nr 19) (ready.pieces.slot key) s.machine t ∧
      SchedulerParkedEraseInput child lead.length η batch id (ready.pieces.paused key) (r.paused key)
        bufferState (r.buffers key)
  obtain ⟨k,ticks,stores,done⟩ := schedulerReplay_commitMounted lead tail child parkPre parkPost regs callback replayPre.length
    slots ledgerSlots rowCap n m T batch.start.live.length childPC bits floor ε η G batch.start.live rows S virtualStrategy ω virtualTape s ch tapes
    ready.pieces.rows ready.pieces.nodes batch.start.parent scan edit rest key prefixTicks ready liveEdit unmarked rootFits
    parkLayout call extra mounted (by rwa [savedMachine]) view
    (by rwa [message]) log streamAt readyRun.1 readyRun.2 ledger
    (by rw [selected,savedMachine,parent]; exact funext fun i => ready.pieces.projected batch member i)
    heightAt oldHeight logCursor cap
    (by rw [selected,keep 59 (by decide)]; exact (ready.pieces.allocated batch member).2)
    (by rw [keep 59 (by decide),← ready.cursor.width]; exact ready.pieces.nextFits)
    (by rw [selected]; exact (ready.pieces.allocated batch member).2.trans_le slotFit) uniform labels
    (by rw [bufferAt]; exact arrayAt)
    (Or.inr (by rw [head,bufferAt]; exact (lowMeta batch member).trans (Nat.le_add_right _ _)))
    (by rw [head]; exact (lowMeta batch member).trans (by omega))
    (by rw [bufferAt]; exact (Nat.lt_of_lt_of_le separated (Nat.le_add_right _ _)))
    (by rw [head]; exact (metadataReg batch member).1) (by
      dsimp only
      intro t tick nodes active alive fetch _ current stored book metadata frame
      let updated := ready.pieces.commit_erase batch member id _ _ nodes frame selected (width.trans ready.cursor.width.symm)
        (mounted.floorAt.trans ready.cursor.offset.symm) (keep 57 (by decide)) (keep 59 (by decide))
        (fun i hi => high i (lowRam.trans hi)) real
        (fun b hb j => unchanged _ (Or.inl (by have := lowMeta b hb; have := j.isLt; omega)))
        (fun b hb => ⟨(metadataReg b hb).1,(lowMeta b hb).trans (by omega)⟩)
        (current.trans childGraph) stored metadata (by rwa [← parent] )
      have sampled := samplerActivation_parkedCheckpoint strength η changed virtualStrategy virtualTape
        (saved.tick+1) tick ch nextNative active alive fetch
      let v := (onlineStep child batch.start.parent.length batch.start.live.length 0 batch.start.live.length
        η batch.start.live true virtualStrategy virtualTape)^[tick] ch
      let stopped := pausedYield child batch.start.parent.length batch.start.live.length 0 batch.start.live.length
        η batch.start.live true virtualTape v
      have pauses : updated.paused = Function.update ready.pieces.paused key stopped := rfl
      have freshPaused : updated.paused key = stopped := by rw [pauses,Function.update_self]
      have frameAt : SchedulerPrivateCommitFrame ledgerSlots rowCap q.machine t := frame
      have chosen : q.machine.nr 1 = ready.pieces.slot key := selected
      have offset : q.machine.nr 56 = s.machine.nr 56 := mounted.floorAt.trans ready.cursor.offset.symm
      have calibrated : SchedulerCalibrationFrame s.machine q.machine :=
        ⟨keep 38 (by decide),keep 61 (by decide),strengthAtMount⟩
      refine ⟨updated,freshPaused,?_,rfl,(frameAt.control 59 (by decide)).trans (keep 59 (by decide)),?_,?_,?_,?_,?_⟩
      · rw [freshPaused]
        exact sampled
      · intro other different
        rw [pauses,Function.update_of_ne different]
      · apply SchedulerPrivateTransition.of_commit frameAt chosen (width.trans ready.cursor.width.symm) offset
        intro ctx fit positive other i
        refine ⟨high _ ?_,by rw [real]⟩
        exact lowRam.trans ((Nat.le_add_right _ _).trans (mountedEdit_le_contextAddress _ _ _))
      · exact SchedulerPrivateArrays.of_commit (upper := bufferState.nr 19) (allocation := 0) frameAt chosen offset
          (keep 57 (by decide)) (keep 41 (by decide)) (keep 63 (by decide)) (keep 58 (by decide))
          (fun i below => ⟨unchanged i (Or.inl below),by rw [real]⟩)
          calibrated
      · intro i above inside outside «protected»
        exact frameAt.keeps_prepared_cell chosen offset
          (keep 57 (by decide)) above inside «protected» ⟨unchanged i outside,by rw [real]⟩
      · let buffer := updated.buffers key
        let nextPC := schedulerChildEntry lead.length child (v.machine.pc+1)
        have registers : buffer.nr = Function.update (Function.update q.machine.nr 54 nextPC) 56 (t.nr 56) := by
          change Function.update
            (Function.update ready.pieces.buffers key {q.machine with nr := Function.update q.machine.nr 54 nextPC}
              key).nr 56 (t.nr 56) = _
          rw [Function.update_self]
        have regsAt (j : ℕ) (hj : 17 ≤ j ∧ j ≤ 24) : buffer.nr j = q.machine.nr j := by
          rw [registers,Function.update_of_ne (by omega : j ≠ 56),Function.update_of_ne (by omega : j ≠ 54)]
        have floorAt : buffer.nr 56 = q.machine.nr 56 := by
          rw [registers,Function.update_self]
          exact frameAt.control 56 (by decide)
        have baseAt (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 20) :
            3*(ledgerSlots*rowCap+1) < q.machine.nr j ∧ metadataHead q.machine+9 ≤ q.machine.nr j := by
          rw [mountedBases j lo (by omega),head]
          exact inputsAbove j lo hi
        have cells (i : ℕ) (above : 3*(ledgerSlots*rowCap+1) < i)
            (below : i < q.machine.nr 56) (past : metadataHead q.machine+9 ≤ i) :
            buffer.nm i = q.machine.nm i ∧ buffer.rm i = q.machine.rm i := by
          exact frameAt.arrays i above below (Or.inr past)
        have preserved : ChildInputArrays buffer batch.start.parent.length batch.start.live.length
            η batch.start.live ([1,id],[]) := by
          apply arrays.preserve_cells regsAt floorAt
          · intro j lo hi i low within
            exact (cells i ((baseAt j lo hi).1.trans_le low) (within.trans_le (arrays.reserved j lo hi))
              ((baseAt j lo hi).2.trans low)).1
          · intro j lo hi i low within
            exact (cells i ((baseAt j lo hi).1.trans_le low) (within.trans_le (arrays.reserved j lo hi))
              ((baseAt j lo hi).2.trans low)).2
        have labelsInBuffer : ChildArray buffer.nm (buffer.nr 19+4) batch.start.parent.length batch.start.parent := by
          rw [regsAt 19 (by decide)]
          refine ⟨labels.length_eq,fun i bound => ?_⟩
          have beforeFloor : q.machine.nr 19+4+batch.start.parent.length ≤ q.machine.nr 56 := by
            rw [bufferAt,mounted.floorAt]
            exact arrayAt
          have ⟨above,past⟩ := baseAt 19 (by decide) (by decide)
          exact (cells _ (by omega) (by omega) (by omega)).1.trans (labels.cells i bound)
        change v.done = false at active
        change v.machine.halted = false at alive
        change child[v.machine.pc]? = some .yield at fetch
        have stoppedPC : stopped.machine.pc = v.machine.pc+1 := by
          simp [stopped,pausedYield,onlineStep,active,alive,fetch,deliver_empty_message]
        have storedTarget : buffer.nr 54 = schedulerChildEntry lead.length child stopped.machine.pc := by
          rw [registers,Function.update_of_ne (by decide : 54 ≠ 56),Function.update_self,stoppedPC]
        have grow := scheduler_erase_draw_prefix child batch.start.parent.length batch.start.live.length
          batch.start.live.length η batch.start.live virtualStrategy virtualTape ch tick
        have stoppedHistory := (pausedYield_visible_frame (ω := virtualTape) (b := 0) (T := batch.start.live.length)
          (n := batch.start.parent.length) (m := batch.start.live.length) (ε := η) (G := batch.start.live)
          (dec := true) active alive fetch).2.2.2.2
        rw [time,← stoppedHistory] at grow
        have lengths : q.machine.nr 23 = 2 ∧ q.machine.nr 24 = 0 := by
          exact ⟨arrays.updateN.length_eq,arrays.updateR.length_eq⟩
        refine ⟨preserved,fun j lo hi => (regsAt j (by omega)).trans (mountedBases j lo hi),
          (regsAt 23 (by decide)).trans lengths.1,(regsAt 24 (by decide)).trans lengths.2,labelsInBuffer,
          ?_,?_,?_⟩
        · rw [freshPaused]
          exact storedTarget
        · rw [freshPaused,stoppedPC]
          by_contra! outside
          rw [List.getElem?_eq_none (by omega)] at fetch
          contradiction
        · rwa [freshPaused])

  obtain ⟨bound,writes,⟨next,extraReady⟩,work,outputs,graph,vRunning,vLive,fetch,prior,stream,observe,visit⟩ := done
  let v := (onlineStep child batch.start.parent.length batch.start.live.length 0 batch.start.live.length η batch.start.live true
    virtualStrategy virtualTape)^[k] ch
  let fresh := pausedYield child batch.start.parent.length batch.start.live.length 0 batch.start.live.length η batch.start.live true virtualTape v
  have sameBatches : (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit := by
    simp [edit,advanceFrameReplay,unmarked]
  change extra fresh (routed^[ticks] (s,tapes)).1.machine
    (cast (congrArg (fun batches => SchedulerLiveLedger regs batches (routed^[ticks] (s,tapes)).1.machine)
      sameBatches) next.pieces) at extraReady
  dsimp only [extra] at extraReady
  rw [SchedulerLiveLedger.transport_paused sameBatches next.pieces,
    SchedulerLiveLedger.transport_slot sameBatches next.pieces,
    schedulerLedger_transport_buffers sameBatches next.pieces] at extraReady
  have seen : next.pieces.paused key = fresh := by
    exact extraReady.1
  have unique : (paused.G.map Edge.id).Nodup := by
    rw [ready.pieces.graph batch member]
    have sub : batch.checkpoint.live.Sublist batch.start.live := batch.mountedEdit_checkpoint_live_sublist
    exact (sub.map Edge.id).nodup validBirth.1
  have cap := saved.deletion_height ([1,id],[]) reply strengthPos validBirth unitBirth positiveη unitTape unique k
    running vRunning vLive fetch prior
  have sameHeight : fresh.machine.nm 0 = v.machine.nm 0 := by
    have runningAt : v.done = false := vRunning
    have liveAt : v.machine.halted = false := vLive
    have yieldAt : child[v.machine.pc]? = some .yield := fetch
    simp [fresh,pausedYield,onlineStep,runningAt,liveAt,yieldAt,deliver_empty_message]
  have draws := pausedYield_visible_frame (ω := virtualTape) (b := 0) (T := batch.start.live.length) (n := batch.start.parent.length)
    (m := batch.start.live.length) (ε := η) (G := batch.start.live) (dec := true) vRunning vLive fetch
  let gap := max (paused.machine.nm 0) (v.machine.nm 0)-min (paused.machine.nm 0) (v.machine.nm 0)
  have raw : ticks-prefixTicks ≤ (k*(4*bits+18)+2)+(regs.length*(4*bits+11)+24)+
      (12*bits+46+gap*(3+(28*bits+197))+
        stores.length*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197))) := by
    have oldSize : ch.machine.nm 0 = paused.machine.nm 0 :=
      congrArg (fun machine : ArithmeticState => machine.nm 0) savedMachine
    have normalized : ticks ≤ prefixTicks+(k*(4*bits+18)+2)+(regs.length*(4*bits+11)+24)+
        (12*bits+46+gap*(3+(28*bits+197))+
          stores.length*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197))) := by
      simpa only [oldSize,gap] using bound
    omega
  have rate := scheduler_child_callback_charge writes raw
  have elapsed := onlineStep_live_work child batch.start.parent.length batch.start.live.length 0
    batch.start.live.length η batch.start.live true virtualStrategy virtualTape ch k vRunning vLive
  have resumed := resumeYield_no_charge batch.start.parent.length batch.start.live.length 0 batch.start.live.length true
    paused ([1,id],[])
  have countDraws := schedulerDrawCount_le_ticks child batch.start.parent.length batch.start.live.length 0
    batch.start.live.length η batch.start.live true virtualStrategy virtualTape ch k
  have slotKept : next.pieces.slot = ready.pieces.slot := by
    exact extraReady.2.2.1
  have allocation : (routed^[ticks] (s,tapes)).1.machine.nr 59 = s.machine.nr 59 := extraReady.2.2.2.1
  have others : ∀ other, other ≠ key → next.pieces.paused other = ready.pieces.paused other := by
    exact extraReady.2.2.2.2.1
  refine ⟨k,ticks,next,outputs,graph,work,?_,?_,?_,slotKept,allocation,others,?_,?_,?_,?_,?_,
    extraReady.2.2.2.2.2.1,extraReady.2.2.2.2.2.2.1,extraReady.2.2.2.2.2.2.2.1,?_,extraReady.2.2.2.2.2.2.2.2,?_⟩
  · rw [seen,sameHeight]
    change ticks ≤ prefixTicks+768*(regs.length+1)*(bits+1)^2*(k+gap+1)
    omega
  · rw [seen,sameHeight,draws.2.2.2.2]
    exact cap.1
  · exact extraReady.2.1
  · have freshWork : fresh.work = v.work+1 := draws.2.2.1
    have runWork : v.work = ch.work+k := elapsed
    have resumeWork : ch.work = paused.work := resumed.1
    rw [seen,freshWork,runWork,resumeWork,Nat.add_assoc]
  · rw [seen,draws.1,prior,resumed.2.1,List.length_append,List.length_singleton]
  · rw [seen,sameHeight]
    have counted : v.history.2.2.length ≤ ch.history.2.2.length+k := countDraws
    rw [time] at counted
    have growth : v.machine.nm 0+paused.history.2.2.length ≤ paused.machine.nm 0+v.history.2.2.length := cap.1
    change v.machine.nm 0 ≤ paused.machine.nm 0+k
    omega
  · rw [seen,sameHeight]
    exact cap.2
  · rw [stream,selectedTape,seen,draws.2.2.2.2]
  · intro full readCounts sameUnread
    have observed := observe full readCounts sameUnread
    have history : fresh.history.2.2 = v.history.2.2 := draws.2.2.2.2
    rw [seen,history]
    have atSlot : schedulerActiveSlot slots
        ((onlineStep (compiledSchedulerChild lead callback child tail) n m 0 T ε G false S ω)^[prefixTicks] s) =
        ⟨ready.pieces.slot key,tapeFit⟩ := selectedTape
    have timeAt : ch.history.2.2.length = paused.history.2.2.length := congrArg List.length time
    simpa only [atSlot,timeAt] using observed
  · refine ⟨prefixTicks,mountTrace,?_⟩
    have chosen : q.machine.nr 1 = ready.pieces.slot key := selected
    have actual : Nonempty (SchedulerChildVisit P (fun i : ℕ => (routed^[i] (s,tapes)).1)
        prefixTicks callback lead.length (schedulerChildEntry lead.length child child.length) (q.machine.nr 1) ticks
        (schedulerCallbackEnd parkPre.length replayPre.length regs)) := visit
    rw [chosen] at actual
    exact actual

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction
open private scheduler_mounted_edit_proposition_13 scheduler_mounted_edit_proposition_14 scheduler_mounted_edit_proposition_15 scheduler_mounted_edit_proposition_16 from Definitions.hex_a7.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch

theorem solution :
  scheduler_mounted_edit_proposition_13 ∧
  scheduler_mounted_edit_proposition_14 ∧
  scheduler_mounted_edit_proposition_15 ∧
  scheduler_mounted_edit_proposition_16 :=
  ⟨@SchedulerPrivateVisit.count,
   @schedulerReplay_commitMounted,
   @schedulerReplay_liveBirth,
   @schedulerReplay_liveErase⟩

#print axioms solution
