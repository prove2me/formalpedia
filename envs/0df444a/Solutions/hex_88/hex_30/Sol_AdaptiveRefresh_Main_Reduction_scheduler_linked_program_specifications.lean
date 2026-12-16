-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_linked_program_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T09:11:02.677486+00:00
-- url     : https://prove2.me/submissions/cdef8e2c-80bf-4734-8ab6-509cd0e245fb

import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram
import Theorems.hex_dc.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_coordinator_layout_specifications
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private blocks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private childBody from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private plainHooks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

private theorem linkedProgramImported_schedulerCoordinator_passes_split : (∀ (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before replayPrefix : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay ++
          schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core) ∧
      base+before.length = loc.prepass ∧ base+replayPrefix.length = loc.replay ∧
      replayPrefix = before ++ (schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.2.2.1

private theorem linkedProgramImported_schedulerCoordinator_publish_split : (∀ (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before after : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ schedulerPublishCode loc.publish loc.resume regs ++ after ∧
      base+before.length = loc.publish) :=
  scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.1

private theorem linkedProgramImported_scheduler_start_absolute : (∀ (C K d : ℕ) (suffix : OnlineProgram)
    (targets : ∀ op ∈ suffix, SchedulerTargetsAtLeast (schedulerInitializedPrefix C K d).length op),
    let front := schedulerInitializedPrefix C K d
    let continuation := suffix.map (relativeSchedulerInstruction front.length)
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = front ++ suffix) :=
  scheduler_start_layout_specifications.2.1

private theorem linkedProgramImported_schedulerBootCode_length : (∀ (base K entry : ℕ),
    (schedulerBootCode base K entry).length = 80) :=
  scheduler_start_layout_specifications.2.2.1

private theorem linkedProgramImported_schedulerProgram_decomposer : (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ suffix : OnlineProgram, schedulerProgram front decomp child coordinator onDecomposition onChild =
      compiledSchedulerChild front (coordStart+onDecomposition) decomp suffix) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.1

private theorem linkedProgramImported_schedulerProgram_child : (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ leading : OnlineProgram, leading.length = childStart ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild =
        compiledSchedulerChild leading (coordStart+onChild) child coordinator) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem linkedProgramImported_schedulerProgram_coordinator_split : (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    ∃ pre : OnlineProgram, pre.length = front.length+schedulerBodyLength decomp+schedulerBodyLength child ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild = pre++coordinator) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem childTargets (base start callback pc : ℕ) (P : OnlineProgram)
    (placed : base ≤ start) (after : base ≤ callback) :
    ∀ op, ∀ ins ∈ schedulerChildOp (schedulerChildEntry start P) callback pc op,
      SchedulerTargetsAtLeast base ins := by
  have loc (j : ℕ) : base ≤ schedulerChildEntry start P j := by
    unfold schedulerChildEntry
    omega
  have access (bank store : Bool) (a v : ℕ) :
      ∀ ins ∈ contextAccessBlock (schedulerChildEntry start P pc) bank store a v,
        SchedulerTargetsAtLeast base ins := by
    intro ins h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨core,_,rfl⟩ := List.mem_map.mp h
      cases core <;> simp [relocateBranch,SchedulerTargetsAtLeast] <;> have := loc pc <;> omega
    · cases store
      · simp at h
      · obtain ⟨core,member,rfl⟩ := List.mem_map.mp h
        simp [appendStoreLogCode] at member
        rcases member with rfl|rfl|rfl|rfl|rfl <;> trivial
  have input (bank : Bool) (reg len dst addr : ℕ) :
      ∀ ins ∈ (virtualReadCode bank (schedulerChildEntry start P pc) reg len dst addr).map .core,
        SchedulerTargetsAtLeast base ins := by
    intro ins h
    obtain ⟨op,member,rfl⟩ := List.mem_map.mp h
    cases bank <;> simp [virtualReadCode] at member <;>
      rcases member with rfl|rfl|rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;>
      have := loc pc <;> omega
  intro op ins h
  cases op with
  | core c =>
    cases c <;> simp only [schedulerChildOp,compileChildOp] at h
    all_goals first | exact access _ _ _ _ ins h |
      (have eq := List.mem_singleton.mp h; subst ins; simp [SchedulerTargetsAtLeast,loc])
  | inputNat dst addr => exact input false 17 21 dst addr ins h
  | inputReal dst addr => exact input true 18 22 dst addr ins h
  | updateNat dst addr => exact input false 19 23 dst addr ins h
  | updateReal dst addr => exact input true 20 24 dst addr ins h
  | uniform dst =>
    simp [schedulerChildOp,compileChildOp] at h
    subst ins
    trivial
  | yield =>
    simp only [schedulerChildOp,childPauseCode,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · trivial
    · exact after

private theorem childBodyTargets (base start callback : ℕ) (P : OnlineProgram)
    (placed : base ≤ start) (after : base ≤ callback) :
    ∀ ins ∈ childBody start callback P, SchedulerTargetsAtLeast base ins := by
  intro ins h
  simp only [childBody,List.mem_append,List.mem_singleton] at h
  rcases h with h | rfl
  · unfold blocks at h
    obtain ⟨ops,hops,hin⟩ := List.mem_flatten.mp h
    obtain ⟨j,_,eq⟩ := List.mem_mapIdx.mp hops
    rw [← eq] at hin
    exact childTargets base start callback (0+j) P placed after _ _ hin
  · trivial


private theorem linkedProgramChecked_scheduler_public_program (C K d : ℕ) (boot decomp child coordinator : OnlineProgram)
    (onDecomp onChild : ℕ)
    (targets : ∀ ins ∈ boot ++ coordinator, SchedulerTargetsAtLeast (schedulerInitializedPrefix C K d).length ins) :
    ∃ continuation,
      unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      schedulerProgram (schedulerInitializedPrefix C K d ++ boot) decomp child coordinator onDecomp onChild := by
  let start := schedulerInitializedPrefix C K d
  let front := start ++ boot
  let childStart := front.length+schedulerBodyLength decomp
  let coordStart := childStart+schedulerBodyLength child
  let code := boot ++ childBody front.length (coordStart+onDecomp) decomp ++
    childBody childStart (coordStart+onChild) child ++ coordinator
  refine ⟨code.map (relativeSchedulerInstruction start.length),?_⟩
  have body : schedulerProgram front decomp child coordinator onDecomp onChild = start ++ code := by
    simp [schedulerProgram,code,front,coordStart,childStart,List.append_assoc]
  change _ = schedulerProgram front decomp child coordinator onDecomp onChild
  rw [body]
  apply linkedProgramImported_scheduler_start_absolute
  intro ins h
  simp only [code,List.mem_append] at h
  have placed : start.length ≤ front.length := by simp [front]
  rcases h with ((h|h)|h)|h
  · exact targets ins (List.mem_append_left _ h)
  · exact childBodyTargets start.length front.length (coordStart+onDecomp) decomp placed
      (by dsimp [coordStart,childStart]; omega) ins h
  · exact childBodyTargets start.length childStart (coordStart+onChild) child (by dsimp [childStart]; omega)
      (by dsimp [coordStart,childStart]; omega) ins h
  · exact targets ins (List.mem_append_right _ h)

private theorem linkedProgramChecked_scheduledUnweightedProgram_passes_split (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) :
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
      P = publish ++ schedulerPublishCode loc.publish loc.resume regs ++ suffix := by
  dsimp only
  let start := schedulerInitializedPrefix C K d
  let entry := start.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode start.length samplingK entry
  let child := entry+schedulerBodyLength decomposer
  let base := child+schedulerBodyLength additive
  let targets := schedulerReturnTargets entry decomposer additive
  let coordinator := schedulerCoordinatorProgram base child targets regs retire reconcile true
  let callbacks := schedulerCallbacks regs retire
  obtain ⟨pre,preLen,linked⟩ := linkedProgramImported_schedulerProgram_coordinator_split (start++boot) decomposer additive
    coordinator callbacks.1 callbacks.2
  have link : scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true =
      pre++coordinator := linked
  have baseLen : pre.length = base := by
    rw [preLen,List.length_append,show boot.length = (schedulerBootCode 0 samplingK 0).length by
      rw [linkedProgramImported_schedulerBootCode_length,linkedProgramImported_schedulerBootCode_length]] <;> rfl
  obtain ⟨scan,replay,passes,scanLen,replayLen,replayShape⟩ :=
    linkedProgramImported_schedulerCoordinator_passes_split base child targets regs retire reconcile
  obtain ⟨publish,suffix,yieldCode,publishLen⟩ := linkedProgramImported_schedulerCoordinator_publish_split base child targets regs retire reconcile
  refine ⟨pre++scan,pre++replay,pre++publish,suffix,?_,?_,?_,?_,?_,?_⟩
  · rw [List.length_append,baseLen]; exact scanLen
  · rw [List.length_append,baseLen]; exact replayLen
  · rw [List.length_append,baseLen]; exact publishLen
  · rw [link]
    unfold coordinator
    rw [passes,List.map_append]
    simp only [List.append_assoc,base,child,targets,entry,start]
  · rw [link,replayShape]
    unfold coordinator
    rw [passes,List.map_append]
    simp only [List.append_assoc,base,child,targets,entry,start]
  · rw [link]
    unfold coordinator
    rw [yieldCode]
    simp only [List.append_assoc,base,child,targets,entry,start]

private theorem linkedProgramChecked_scheduledUnweightedProgram_child_views (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) :
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let child := entry+schedulerBodyLength decomposer
    let base := child+schedulerBodyLength additive
    let targets := schedulerReturnTargets entry decomposer additive
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    (∃ before after : OnlineProgram, before.length = entry ∧ P = compiledSchedulerChild before base decomposer after) ∧
    (∃ before after : OnlineProgram, before.length = child ∧ P = compiledSchedulerChild before loc.child additive after) := by
  dsimp only
  let start := schedulerInitializedPrefix C K d
  let entry := start.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode start.length samplingK entry
  let front := start++boot
  let child := entry+schedulerBodyLength decomposer
  let base := child+schedulerBodyLength additive
  let targets := schedulerReturnTargets entry decomposer additive
  let loc := schedulerCoordinatorLocations base targets regs retire reconcile
  let coordinator := schedulerCoordinatorProgram base child targets regs retire reconcile true
  let callbacks := schedulerCallbacks regs retire
  have frontLen : front.length = entry := by simp [front,entry,boot,linkedProgramImported_schedulerBootCode_length]
  have startPC : front.length+schedulerBodyLength decomposer+schedulerBodyLength additive+callbacks.1 = base := by
    simp [frontLen,base,child,callbacks,schedulerCallbacks]
  have childPC : front.length+schedulerBodyLength decomposer+schedulerBodyLength additive+callbacks.2 = loc.child := by
    simp only [frontLen,callbacks,schedulerCallbacks,loc,schedulerCoordinatorLocations]
    dsimp [base,child]
    omega
  obtain ⟨rootTail,rootView⟩ := linkedProgramImported_schedulerProgram_decomposer front decomposer additive coordinator callbacks.1 callbacks.2
  obtain ⟨sampleLead,leadLen,sampleView⟩ := linkedProgramImported_schedulerProgram_child front decomposer additive coordinator callbacks.1 callbacks.2
  rw [startPC] at rootView
  rw [childPC] at sampleView
  exact ⟨⟨front,rootTail,frontLen,rootView⟩,
    ⟨sampleLead,coordinator,by simpa [frontLen,child] using leadLen,sampleView⟩⟩

private theorem linkedProgramChecked_scheduledUnweightedProgram_withArena (C K samplingK d : ℕ)
    (decomposer additive : OnlineProgram) (regs : List (Bool × ℕ))
    (retire reconcile : SchedulerEditHandler) (normalize : Bool)
    (wellPlaced :
      let start := schedulerInitializedPrefix C K d
      let entry := start.length+(schedulerBootCode 0 samplingK 0).length
      let boot := schedulerBootCode start.length samplingK entry
      let childEntry := entry+schedulerBodyLength decomposer
      let coordinator := schedulerCoordinatorProgram (childEntry+schedulerBodyLength additive) childEntry
        (schedulerReturnTargets entry decomposer additive) regs retire reconcile normalize
      ∀ op ∈ boot ++ coordinator, SchedulerTargetsAtLeast start.length op) :
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile normalize := by
  let start := schedulerInitializedPrefix C K d
  let entry := start.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode start.length samplingK entry
  let childEntry := entry+schedulerBodyLength decomposer
  let coordinator := schedulerCoordinatorProgram (childEntry+schedulerBodyLength additive) childEntry
    (schedulerReturnTargets entry decomposer additive) regs retire reconcile normalize
  let callbacks := schedulerCallbacks regs retire
  obtain ⟨code,linked⟩ := linkedProgramChecked_scheduler_public_program C K d boot decomposer additive coordinator
    callbacks.1 callbacks.2 wellPlaced
  exact ⟨code,linked⟩


end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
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
      P = publish ++ schedulerPublishCode loc.publish loc.resume regs ++ suffix) ∧
  (∀ (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let child := entry+schedulerBodyLength decomposer
    let base := child+schedulerBodyLength additive
    let targets := schedulerReturnTargets entry decomposer additive
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    (∃ before after : OnlineProgram, before.length = entry ∧ P = compiledSchedulerChild before base decomposer after) ∧
    (∃ before after : OnlineProgram, before.length = child ∧ P = compiledSchedulerChild before loc.child additive after)) ∧
  (∀ (C K samplingK d : ℕ)
    (decomposer additive : OnlineProgram) (regs : List (Bool × ℕ))
    (retire reconcile : SchedulerEditHandler) (normalize : Bool)
    (wellPlaced :
      let start := schedulerInitializedPrefix C K d
      let entry := start.length+(schedulerBootCode 0 samplingK 0).length
      let boot := schedulerBootCode start.length samplingK entry
      let childEntry := entry+schedulerBodyLength decomposer
      let coordinator := schedulerCoordinatorProgram (childEntry+schedulerBodyLength additive) childEntry
        (schedulerReturnTargets entry decomposer additive) regs retire reconcile normalize
      ∀ op ∈ boot ++ coordinator, SchedulerTargetsAtLeast start.length op),
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile normalize) :=
  ⟨@linkedProgramChecked_scheduledUnweightedProgram_passes_split, @linkedProgramChecked_scheduledUnweightedProgram_child_views, @linkedProgramChecked_scheduledUnweightedProgram_withArena⟩

#print axioms solution
