-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initialized_layout_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:07:25.022399+00:00
-- url     : https://prove2.me/submissions/db52ccaf-350a-4019-b313-54446bc07564

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
import Theorems.hex_dc.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_coordinator_layout_specifications
import Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_54.hex_05.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_table_specifications
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportLocations from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialReportGates from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private coordinatorReconcileLength from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private width from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private blocks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private childBody from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

private theorem SchedulerBlockAt.append : (∀ {P : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (extra : OnlineProgram),
    SchedulerBlockAt (P++extra) address code) :=
  scheduler_coordinator_layout_specifications.2.2.1

private theorem SchedulerBlockAt.set_outside : (∀ {P : OnlineProgram} {address index : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code)
    (outside : index < address ∨ address+code.length ≤ index) (op : OnlineInstruction),
    SchedulerBlockAt (P.set index op) address code) :=
  scheduler_coordinator_layout_specifications.2.2.2.1

private theorem SchedulerBlockAt.set_inside : (∀ {P : OnlineProgram} {address offset : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (inside : offset < code.length) (op : OnlineInstruction),
    SchedulerBlockAt (P.set (address+offset) op) address (code.set offset op)) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.1

private theorem initializedLayoutImported_schedulerCoordinator_live_blocks : (∀ (front : OnlineProgram) (entry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let base := front.length
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := front ++ schedulerCoordinatorProgram base entry targets regs retire reconcile true
    SchedulerBlockAt P base (schedulerDecompositionCallback base loc.prepass regs) ∧
    SchedulerBlockAt P loc.retire (retire.code loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth entry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++ reconcile.code loc.reconcile loc.replay) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core)) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.2.1

private theorem initializedLayoutImported_schedulerCallback_size : (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)),
    (schedulerDecompositionCallback base dispatch regs).length =
      (schedulerDecompositionCallback 0 0 regs).length) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.1

private theorem initializedLayoutImported_schedulerErase_size : (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerEraseCode base resume regs).length = (schedulerEraseCode 0 0 regs).length) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.1

private theorem initializedLayoutImported_schedulerBirthLaunch_size : (∀ (base entry : ℕ) (regs : List (Bool × ℕ)),
    (schedulerBirthLaunchCode base entry regs).length = (schedulerBirthLaunchCode 0 0 regs).length) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem initializedLayoutImported_schedulerPublish_size : (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerPublishCode base resume regs).length = (schedulerPublishCode 0 0 regs).length) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.2.2

private theorem initializedLayoutImported_scheduledUnweightedProgram_passes_split : (∀ (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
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

private theorem initializedLayoutImported_scheduledUnweightedProgram_child_views : (∀ (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let child := entry+schedulerBodyLength decomposer
    let base := child+schedulerBodyLength additive
    let targets := schedulerReturnTargets entry decomposer additive
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    (∃ before after : OnlineProgram, before.length = entry ∧ P = compiledSchedulerChild before base decomposer after) ∧
    (∃ before after : OnlineProgram, before.length = child ∧ P = compiledSchedulerChild before loc.child additive after)) :=
  scheduler_linked_program_specifications.2.1

private theorem initializedLayoutImported_schedulerBootCode_length : (∀ (base K entry : ℕ),
    (schedulerBootCode base K entry).length = 80) :=
  scheduler_start_layout_specifications.2.2.1

private theorem initializedLayoutImported_schedulerParkCode_length : (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (schedulerParkCode base regs).length = 14*regs.length+24) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem initializedLayoutImported_schedulerFramePrepassCode_length : (∀ (base retire replay : ℕ),
    (schedulerFramePrepassCode base retire replay).length = 113) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem initializedLayoutImported_schedulerFrameReplayCode_length : (∀ (base publish erase birth : ℕ),
    (schedulerFrameReplayCode base publish erase birth).length = 138) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem initializedLayoutImported_schedulerProgram_prefix : (∀ (front decomposer child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    front <+: schedulerProgram front decomposer child coordinator onDecomposition onChild) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.1

private theorem initializedLayoutImported_schedulerProgram_coordinator_split : (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    ∃ pre : OnlineProgram, pre.length = front.length+schedulerBodyLength decomp+schedulerBodyLength child ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild = pre++coordinator) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem op_length (entry : ℕ → ℕ) (coordinator pc : ℕ) (op : OnlineInstruction) :
    (schedulerChildOp entry coordinator pc op).length = width op := by
  cases op with
  | core op => cases op <;> simp [width,schedulerChildOp,contextAccessBlock,compileChildOp]
  | _ => simp [width,schedulerChildOp,compileChildOp,childPauseCode,virtualReadCode]

private theorem blocks_length (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :
    (blocks entry coord pc ops).length = (ops.map width).sum := by
  induction ops generalizing pc with
  | nil => simp [blocks]
  | cons op rest ih =>
    simpa [blocks,List.mapIdx_cons,op_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using congrArg (width op + ·) (ih (pc+1))

private theorem bodyLength (start callback : ℕ) (P : OnlineProgram) :
    (childBody start callback P).length = schedulerBodyLength P := by
  simp [childBody,schedulerBodyLength,blocks_length]

private theorem splitBody (before after child : OnlineProgram) (callback : ℕ) :
    compiledSchedulerChild before callback child after =
      before ++ childBody before.length callback child ++ after := by
  simp [compiledSchedulerChild,childBody,List.append_assoc]

set_option maxHeartbeats 1000000 in
private theorem initializedLayoutChecked_bernsteinInitializedScheduler_coordinator_blocks (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := entry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    SchedulerBlockAt P coordinator (schedulerDecompositionCallback coordinator gate regs) ∧
    SchedulerBlockAt P loc.retire (schedulerRetireCode loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth childEntry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++
      (schedulerReconcileCode loc.reconcile loc.replay).map .core) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core) ∧
    SchedulerBlockAt P loc.prepass ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) ∧
    SchedulerBlockAt P loc.replay ((schedulerFrameReplayCode loc.replay (gate+2) loc.erase loc.birth).map .core) := by
  dsimp only
  let original := bernsteinSchedulerProgram C K samplingK d decomposer true
  let child := configurableAdditiveProgram 2000 2001
  let regs := schedulerRegisters decomposer child
  let front := schedulerInitializedPrefix C K d
  let entry := front.length+(schedulerBootCode 0 samplingK 0).length
  let childEntry := entry+schedulerBodyLength decomposer
  let coordinator := childEntry+schedulerBodyLength child
  let targets := schedulerReturnTargets entry decomposer child
  let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
  let boot := schedulerBootCode front.length samplingK entry
  let program := schedulerCoordinatorProgram coordinator childEntry targets regs schedulerRetireHandler schedulerReconcileHandler true
  let callbacks := schedulerCallbacks regs schedulerRetireHandler
  let gates := initialReportLocations original.length loc.prepass
  let rootEdit := OnlineInstruction.core (.jump gates.rootGate)
  let replayEdit := OnlineInstruction.core (.natBranch 60 8 gates.publishGate (loc.replay+4))
  let extra := (initialReportGates gates loc.prepass loc.publish ++
    schedulerInitialReportCode gates.normalize loc.prepass ++ schedulerInitialRestoreCode gates.restore loc.publish).map OnlineInstruction.core
  let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
  have final : P = (original.set (loc.dispatch-1) rootEdit |>.set (loc.replay+3) replayEdit)++extra := rfl
  obtain ⟨pre,npre,linked⟩ := initializedLayoutImported_schedulerProgram_coordinator_split (front++boot) decomposer child program callbacks.1 callbacks.2
  have before : pre.length = coordinator := by
    simp only [npre,List.length_append,boot,coordinator,childEntry,entry,initializedLayoutImported_schedulerBootCode_length]
  have whole : original = pre++program := linked
  have blocks := initializedLayoutImported_schedulerCoordinator_live_blocks pre childEntry targets regs schedulerRetireHandler schedulerReconcileHandler
  dsimp only at blocks
  have linkedCoordinator : pre++schedulerCoordinatorProgram coordinator childEntry targets regs
      schedulerRetireHandler schedulerReconcileHandler true = original := whole.symm
  rw [before,linkedCoordinator] at blocks
  obtain ⟨root,retire,erase,birth,publish,park,resume⟩ := blocks
  obtain ⟨scanPre,replayPre,_,_,atScan,atReplay,_,scanShape,replayShape,_⟩ :=
    initializedLayoutImported_scheduledUnweightedProgram_passes_split C K samplingK d decomposer child regs schedulerRetireHandler schedulerReconcileHandler
  have scan : SchedulerBlockAt original loc.prepass ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) :=
    ⟨scanPre,_,atScan,scanShape⟩
  have edit : SchedulerBlockAt original loc.replay ((schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core) :=
    ⟨replayPre,[],atReplay,by rw [List.append_nil]; exact replayShape⟩
  have locations : coordinator < loc.dispatch ∧ loc.dispatch ≤ loc.retire ∧ loc.retire ≤ loc.erase ∧
      loc.erase ≤ loc.birth ∧ loc.birth ≤ loc.publish ∧ loc.publish ≤ loc.child ∧ loc.child ≤ loc.resume ∧
      loc.resume ≤ loc.prepass ∧ loc.prepass ≤ loc.replay := by
    simp only [loc,schedulerCoordinatorLocations]
    have length : 0 < (schedulerDecompositionCallback 0 0 regs).length := by
      simp [schedulerDecompositionCallback]
    omega
  rcases locations with ⟨dispatchAfter,ret,er,bo,pub,pa,re,sc⟩
  have keep {address : ℕ} {code : OnlineProgram} (block : SchedulerBlockAt original address code)
      (start : loc.dispatch ≤ address) (ending : address+code.length ≤ loc.replay) : SchedulerBlockAt P address code := by
    rw [final]
    exact (((block.set_outside (Or.inl (by omega)) rootEdit).set_outside (Or.inr (by omega)) replayEdit).append extra)
  have rootIndex : loc.dispatch-1 = coordinator+((schedulerDecompositionCallback coordinator loc.prepass regs).length-1) := by
    simp [loc,schedulerCoordinatorLocations,schedulerDecompositionCallback,coreAt,List.length_append,List.length_map,
      initializedLayoutImported_schedulerParkCode_length]
    omega
  have rootEnd : coordinator+(schedulerDecompositionCallback coordinator gates.rootGate regs).length = loc.dispatch := by
    rw [initializedLayoutImported_schedulerCallback_size] <;> rfl
  have retireEnd : loc.retire+(schedulerRetireCode loc.retire loc.prepass).length = loc.erase := by
    change loc.retire + (schedulerRetireHandler.code loc.retire loc.prepass).length = loc.erase
    rw [schedulerRetireHandler.size] <;> rfl
  have eraseEnd : loc.erase+(schedulerEraseCode loc.erase loc.resume regs).length = loc.birth := by
    rw [initializedLayoutImported_schedulerErase_size] <;> rfl
  have birthEnd : loc.birth+(schedulerBirthLaunchCode loc.birth childEntry regs).length = loc.publish := by
    rw [initializedLayoutImported_schedulerBirthLaunch_size] <;> rfl
  have publishEnd : loc.publish+(schedulerPublishCode loc.publish loc.resume regs).length = loc.child := by
    rw [initializedLayoutImported_schedulerPublish_size] <;> rfl
  have parkEnd : loc.child+((schedulerParkCode loc.child regs).map OnlineInstruction.core ++
      (schedulerReconcileCode loc.reconcile loc.replay).map OnlineInstruction.core).length = loc.resume := by
    rw [List.length_append,List.length_map,List.length_map,initializedLayoutImported_schedulerParkCode_length,coordinatorReconcileLength]
    have a := initializedLayoutImported_schedulerParkCode_length 0 regs
    change loc.child + (14*regs.length+24+330) = loc.child + (schedulerParkCode 0 regs).length + 330
    rw [a] <;> omega
  have rootRewrite :
      (schedulerDecompositionCallback coordinator loc.prepass regs).set
        ((schedulerDecompositionCallback coordinator loc.prepass regs).length-1) rootEdit =
          schedulerDecompositionCallback coordinator gates.rootGate regs := by
    simp [schedulerDecompositionCallback,rootEdit,List.append_assoc,List.set_append_right]
  have replayRewrite :
      ((schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map OnlineInstruction.core).set 3 replayEdit =
        (schedulerFrameReplayCode loc.replay gates.publishGate loc.erase loc.birth).map OnlineInstruction.core := by
    simp [schedulerFrameReplayCode,rememberRemaining,schedulerEditDispatchCode,replayEdit,List.append_assoc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change SchedulerBlockAt P coordinator (schedulerDecompositionCallback coordinator gates.rootGate regs)
    rw [final]
    have new := root.set_inside (offset := (schedulerDecompositionCallback coordinator loc.prepass regs).length-1)
      (by simp [schedulerDecompositionCallback]) rootEdit
    rw [rootRewrite] at new
    rw [← rootIndex] at new
    have safe : coordinator+(schedulerDecompositionCallback coordinator gates.rootGate regs).length ≤ loc.replay+3 := by
      rw [rootEnd]
      omega
    exact (new.set_outside (Or.inr safe) replayEdit).append extra
  · exact keep (address := loc.retire) retire ret (by rw [retireEnd]; omega)
  · exact keep (address := loc.erase) erase (ret.trans er) (by rw [eraseEnd]; omega)
  · exact keep (address := loc.birth) birth (ret.trans (er.trans bo)) (by rw [birthEnd]; omega)
  · exact keep (address := loc.publish) publish (ret.trans (er.trans (bo.trans pub))) (by rw [publishEnd]; omega)
  · exact keep (address := loc.child) park (by omega) (by rw [parkEnd]; omega)
  · have endAt : loc.resume + ((resumeDispatchCode loc.resume targets).map OnlineInstruction.core).length = loc.prepass := by
      rw [List.length_map] <;> rfl
    exact keep (address := loc.resume) resume (by omega) (by rw [endAt]; omega)
  · have endAt : loc.prepass + ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map OnlineInstruction.core).length =
        loc.replay := by simp [loc,schedulerCoordinatorLocations,initializedLayoutImported_schedulerFramePrepassCode_length]
    exact keep (address := loc.prepass) scan (by omega) (by rw [endAt])
  · change SchedulerBlockAt P loc.replay
      ((schedulerFrameReplayCode loc.replay gates.publishGate loc.erase loc.birth).map .core)
    rw [final]
    have rootBefore : loc.dispatch-1 < loc.replay := by omega
    have new := (edit.set_outside (Or.inl rootBefore) rootEdit).set_inside (offset := 3)
      (by simp [initializedLayoutImported_schedulerFrameReplayCode_length]) replayEdit
    rw [replayRewrite] at new
    exact new.append extra


private theorem compiledSchedulerChild_install_suffix (lead tail child extra : OnlineProgram)
    (callback a b : ℕ) (first second : OnlineInstruction)
    (apos : lead.length+schedulerBodyLength child ≤ a)
    (bpos : lead.length+schedulerBodyLength child ≤ b) :
    ∃ rest, ((compiledSchedulerChild lead callback child tail).set a first |>.set b second)++extra =
      compiledSchedulerChild lead callback child rest := by
  let body := childBody lead.length callback child
  let done := lead++body
  have length : done.length = lead.length+schedulerBodyLength child := by simp [done,body,bodyLength]
  let rest := (tail.set (a-done.length) first).set (b-done.length) second ++ extra
  refine ⟨rest,?_⟩
  rw [splitBody,splitBody]
  change (((lead++body)++tail).set a first |>.set b second)++extra = (lead++body)++rest
  rw [List.set_append_right _ _ (by simpa only [← length] using apos),
    List.set_append_right _ _ (by simpa only [← length] using bpos),List.append_assoc]


private theorem initializedLayoutChecked_bernsteinInitializedScheduler_child_views (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    let child := configurableAdditiveProgram 2000 2001
    let start := schedulerInitializedPrefix C K d
    let front := start.length+(schedulerBootCode 0 samplingK 0).length
    let boot := schedulerBootCode start.length samplingK front
    let entry := front+schedulerBodyLength decomposer
    let coord := entry+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coord (schedulerReturnTargets front decomposer child)
      (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    (∃ tail : OnlineProgram, P = compiledSchedulerChild (start++boot) coord decomposer tail) ∧
    (∃ lead tail : OnlineProgram, lead.length = entry ∧ P = compiledSchedulerChild lead loc.child child tail) := by
  let child := configurableAdditiveProgram 2000 2001
  let start := schedulerInitializedPrefix C K d
  let front := start.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode start.length samplingK front
  let entry := front+schedulerBodyLength decomposer
  let coord := entry+schedulerBodyLength child
  let loc := schedulerCoordinatorLocations coord (schedulerReturnTargets front decomposer child)
    (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
  let ordinary := bernsteinSchedulerProgram C K samplingK d decomposer true
  let init := initialReportLocations ordinary.length loc.prepass
  let first := OnlineInstruction.core (.jump init.rootGate)
  let second := OnlineInstruction.core (.natBranch 60 8 init.publishGate (loc.replay+4))
  let tail := (initialReportGates init loc.prepass loc.publish ++
    schedulerInitialReportCode init.normalize loc.prepass ++
    schedulerInitialRestoreCode init.restore loc.publish).map OnlineInstruction.core
  have left : coord ≤ loc.dispatch-1 := by
    have one : 1 ≤ (schedulerDecompositionCallback 0 0 (schedulerRegisters decomposer child)).length := by
      simp [schedulerDecompositionCallback] <;> omega
    dsimp only [loc,schedulerCoordinatorLocations]
    omega
  have right : coord ≤ loc.replay+3 := by dsimp only [loc,schedulerCoordinatorLocations]; omega
  have rootFits : front+schedulerBodyLength decomposer ≤ coord := by dsimp [coord,entry]; omega
  obtain ⟨⟨rootLead,rootTail,hRoot,rootLayout⟩,⟨childLead,childTail,hChild,childLayout⟩⟩ :=
    initializedLayoutImported_scheduledUnweightedProgram_child_views C K samplingK d decomposer child (schedulerRegisters decomposer child)
      schedulerRetireHandler schedulerReconcileHandler
  change ordinary = compiledSchedulerChild rootLead coord decomposer rootTail at rootLayout
  change ordinary = compiledSchedulerChild childLead loc.child child childTail at childLayout
  change rootLead.length = front at hRoot
  change childLead.length = entry at hChild
  obtain ⟨afterRoot,rerouteRoot⟩ :=
    compiledSchedulerChild_install_suffix rootLead rootTail decomposer tail coord (loc.dispatch-1)
      (loc.replay+3) first second (by rw [hRoot]; exact rootFits.trans left) (by rw [hRoot]; exact rootFits.trans right)
  obtain ⟨afterChild,rerouteChild⟩ :=
    compiledSchedulerChild_install_suffix childLead childTail child tail loc.child (loc.dispatch-1)
      (loc.replay+3) first second (by rw [hChild]; exact left) (by rw [hChild]; exact right)
  rw [← rootLayout] at rerouteRoot
  rw [← childLayout] at rerouteChild
  have bootSize : (start++boot).length = front := by simp [start,boot,front,initializedLayoutImported_schedulerBootCode_length]
  have bootPrefix : (start++boot) <+: ordinary := by
    unfold ordinary bernsteinSchedulerProgram scheduledUnweightedProgram
    exact initializedLayoutImported_schedulerProgram_prefix _ _ _ _ _ _
  have rootPrefix : rootLead <+: ordinary := by
    rw [rootLayout,splitBody,List.append_assoc]
    exact List.prefix_append _ _
  have same : rootLead = start++boot := by
    rw [List.prefix_iff_eq_take.mp rootPrefix,List.prefix_iff_eq_take.mp bootPrefix,hRoot,bootSize]
  exact ⟨⟨afterRoot,by rwa [← same]⟩,⟨childLead,afterChild,hChild,rerouteChild⟩⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := entry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    SchedulerBlockAt P coordinator (schedulerDecompositionCallback coordinator gate regs) ∧
    SchedulerBlockAt P loc.retire (schedulerRetireCode loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth childEntry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++
      (schedulerReconcileCode loc.reconcile loc.replay).map .core) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core) ∧
    SchedulerBlockAt P loc.prepass ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) ∧
    SchedulerBlockAt P loc.replay ((schedulerFrameReplayCode loc.replay (gate+2) loc.erase loc.birth).map .core)) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let start := schedulerInitializedPrefix C K d
    let front := start.length+(schedulerBootCode 0 samplingK 0).length
    let boot := schedulerBootCode start.length samplingK front
    let entry := front+schedulerBodyLength decomposer
    let coord := entry+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coord (schedulerReturnTargets front decomposer child)
      (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    (∃ tail : OnlineProgram, P = compiledSchedulerChild (start++boot) coord decomposer tail) ∧
    (∃ lead tail : OnlineProgram, lead.length = entry ∧ P = compiledSchedulerChild lead loc.child child tail)) :=
  ⟨@initializedLayoutChecked_bernsteinInitializedScheduler_coordinator_blocks, @initializedLayoutChecked_bernsteinInitializedScheduler_child_views⟩

#print axioms solution
