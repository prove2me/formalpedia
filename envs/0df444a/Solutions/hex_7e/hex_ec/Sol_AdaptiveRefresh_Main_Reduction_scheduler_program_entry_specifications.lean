-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_program_entry_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T09:47:25.901143+00:00
-- url     : https://prove2.me/submissions/16fdc9a4-b8d7-4c8f-bd68-72d204c87436

import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram
import Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private retireHeadTest from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthHeaderCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthParentSetupCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthEdgeSetupCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthRealSetupCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthNaturalInputCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthParentsCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthAllocateSlotCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthSelectSlotCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthHeadSelectCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private writeUnitWeights from Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
open private relocateKernel from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private readReconcileHead from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private readIndexedRow from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private reconcileRowPointer from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private reconcileRowInit from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private reconcileRowSelect from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private scratchPackedInstruction from Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
open private placeCode from Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
open private packedRowInput from Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
open private eraseLedgerPrepareCode from Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
open private registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

private theorem programEntryImported_scheduledUnweightedProgram_withArena : (∀ (C K samplingK d : ℕ)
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
  scheduler_linked_program_specifications.2.2

private theorem programEntryImported_schedulerBoot_targets : (∀ (base K entry : ℕ) (safe : base ≤ entry),
    ∀ op ∈ schedulerBootCode base K entry, SchedulerTargetsAtLeast base op) :=
  scheduler_start_layout_specifications.2.2.2.1

private theorem programEntryImported_schedulerReturnTargets_after_front : (∀ (front : ℕ) (decomp child : OnlineProgram)
    (address : ℕ) (inTable : address ∈ schedulerReturnTargets front decomp child),
    front ≤ address) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem programEntryImported_schedulerParkCode_length : (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (schedulerParkCode base regs).length = 14*regs.length+24) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem coreAt_targets {lower base : ℕ} (places : lower ≤ base)
    (code : List ArithmeticInstruction) :
    ∀ op ∈ coreAt base code, SchedulerTargetsAtLeast lower op := by
  intro op h
  obtain ⟨ins,_,rfl⟩ := List.mem_map.mp h
  cases ins <;> simp [SchedulerTargetsAtLeast,relocateBranch] <;> omega

private theorem saveRegisters_targets (lower base : ℕ) (regs : List (Bool × ℕ)) (fits : lower ≤ base) :
    ∀ op ∈ (saveChildRegistersCode base regs).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  induction regs generalizing base with
  | nil => simp [saveChildRegistersCode]
  | cons r rs ih =>
    obtain ⟨bank,index⟩ := r
    intro op h
    simp only [saveChildRegistersCode,List.map_append,List.mem_append] at h
    rcases h with localBlock|later
    · apply coreAt_targets fits _ op
      simpa only [coreAt,List.map_map,Function.comp_def] using localBlock
    · exact ih (base+14) (by omega) op later

private theorem restoreRegisters_targets (lower base : ℕ) (regs : List (Bool × ℕ)) (fits : lower ≤ base) :
    ∀ op ∈ (restoreChildRegistersCode base regs).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  induction regs generalizing base with
  | nil => simp [restoreChildRegistersCode]
  | cons r rs ih =>
    obtain ⟨bank,index⟩ := r
    intro op h
    simp only [restoreChildRegistersCode,List.map_append,List.mem_append] at h
    rcases h with localBlock|later
    · apply coreAt_targets fits _ op
      simpa only [coreAt,List.map_map,Function.comp_def] using localBlock
    · exact ih (base+14) (by omega) op later

private theorem park_targets (lower base : ℕ) (regs : List (Bool × ℕ)) (fits : lower ≤ base) :
    ∀ op ∈ (schedulerParkCode base regs).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  intro op h
  simp only [schedulerParkCode,List.map_append,List.mem_append] at h
  rcases h with save|metadata
  · exact saveRegisters_targets _ _ _ fits op save
  · apply coreAt_targets (show lower ≤ base+14*regs.length by omega) _ op
    simpa only [coreAt,List.map_map,Function.comp_def] using metadata

private theorem mount_targets (lower base : ℕ) (regs : List (Bool × ℕ)) (fits : lower ≤ base) :
    ∀ op ∈ (schedulerMountCode base regs).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  intro op h
  simp only [schedulerMountCode,List.map_append,List.mem_append] at h
  rcases h with metadata|restore
  · apply coreAt_targets fits _ op
    simpa only [coreAt,List.map_map,Function.comp_def] using metadata
  · exact restoreRegisters_targets _ _ _ (by omega) op restore

private theorem programEntryChecked_schedulerResume_targets (lower base : ℕ) (targets : List ℕ) (placed : lower ≤ base)
    (inside : ∀ target ∈ targets, lower ≤ target) :
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  induction targets generalizing base with
  | nil =>
    intro op h
    simp [resumeDispatchCode] at h
    subst op
    trivial
  | cons target rest ih =>
    intro op h
    have head := inside target (by simp)
    have tail : ∀ t ∈ rest, lower ≤ t := fun t ht => inside t (List.mem_cons_of_mem _ ht)
    simp only [resumeDispatchCode,List.map_append,List.mem_append] at h
    rcases h with h|h
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;> omega
    · exact ih (base+3) (by omega) tail op h

private theorem relocatedCore_targets {lower base : ℕ} (safe : lower ≤ base)
    (code : List ArithmeticInstruction) :
    ∀ op ∈ (code.map (relocateBranch base)).map OnlineInstruction.core,
      SchedulerTargetsAtLeast lower op := by
  simpa only [coreAt,List.map_map,Function.comp_def] using coreAt_targets safe code

private theorem directRelocate_targets {lower base : ℕ} (safe : lower ≤ base)
    (code : List ArithmeticInstruction) :
    ∀ op ∈ code.map (fun ins => OnlineInstruction.core (relocateBranch base ins)),
      SchedulerTargetsAtLeast lower op := coreAt_targets safe code



private theorem decompositionCallback_targets {lower base dispatch : ℕ}
    (regs : List (Bool × ℕ)) (placed : lower ≤ base) (next : lower ≤ dispatch) :
    ∀ op ∈ schedulerDecompositionCallback base dispatch regs, SchedulerTargetsAtLeast lower op := by
  simp only [schedulerDecompositionCallback,List.forall_mem_append]
  refine ⟨⟨park_targets _ _ regs placed,coreAt_targets (by omega) _⟩,?_⟩
  simpa [List.forall_mem_cons,SchedulerTargetsAtLeast] using next

private theorem editDispatch_targets {lower base finish remove erase birth : ℕ}
    (placed : lower ≤ base) (endTarget : lower ≤ finish) (removeTarget : lower ≤ remove)
    (eraseTarget : lower ≤ erase) (birthTarget : lower ≤ birth) :
    ∀ op ∈ (schedulerEditDispatchCode base finish remove erase birth).map OnlineInstruction.core,
      SchedulerTargetsAtLeast lower op := by
  unfold schedulerEditDispatchCode
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact relocatedCore_targets (by omega) _
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega

private theorem framePrepass_targets {lower base retire replay : ℕ} (placed : lower ≤ base)
    (retireTarget : lower ≤ retire) (replayTarget : lower ≤ replay) :
    ∀ op ∈ (schedulerFramePrepassCode base retire replay).map OnlineInstruction.core,
      SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerFramePrepassCode,rememberRemaining,markRemoval]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact editDispatch_targets (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact relocatedCore_targets (by omega) _
    | simp only [SchedulerTargetsAtLeast] <;> omega

private theorem frameReplay_targets {lower base publish erase birth : ℕ} (placed : lower ≤ base)
    (publishTarget : lower ≤ publish) (eraseTarget : lower ≤ erase) (birthTarget : lower ≤ birth) :
    ∀ op ∈ (schedulerFrameReplayCode base publish erase birth).map OnlineInstruction.core,
      SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerFrameReplayCode,rememberRemaining,replayRemoval,replayIfSurvives]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact editDispatch_targets (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact relocatedCore_targets (by omega) _
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega

private theorem selectPiece_targets {lower base : ℕ} (placed : lower ≤ base) :
    ∀ op ∈ schedulerSelectPiece base, SchedulerTargetsAtLeast lower op := by
  unfold schedulerSelectPiece
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals first | exact coreAt_targets (by omega) _ | trivial

private theorem childHeight_targets {lower base : ℕ} (placed : lower ≤ base) :
    ∀ op ∈ (schedulerChildHeightCode base).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  unfold schedulerChildHeightCode relocateKernel
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals first | exact relocatedCore_targets (by omega) _ | trivial

private theorem eraseCode_targets {lower base resume : ℕ} (regs : List (Bool × ℕ))
    (placed : lower ≤ base) (next : lower ≤ resume) :
    ∀ op ∈ schedulerEraseCode base resume regs, SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerEraseCode,childDeletionCode,resetStoreLogCode]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals first | exact selectPiece_targets (by omega) | exact mount_targets _ _ _ (by omega) |
    exact childHeight_targets (by omega) | trivial

private theorem publish_targets {lower base resume : ℕ} (regs : List (Bool × ℕ))
    (placed : lower ≤ base) (next : lower ≤ resume) :
    ∀ op ∈ schedulerPublishCode base resume regs, SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerPublishCode,unweightedUpdateGuard,decomposerUpdateSetup,copyDecomposerNatCode,
    resetStoreLogCode]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact mount_targets _ _ _ (by omega)
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega


private theorem birthCode_targets {lower base : ℕ} (placed : lower ≤ base) :
    ∀ op ∈ schedulerBirthCode base, SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerBirthCode,birthNaturalInputCode,birthParentsCode,birthHeaderCode,birthParentSetupCode,
    birthEdgeSetupCode,birthRealSetupCode,allocateChildInputCode,writeUnitWeights]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact relocatedCore_targets (by omega) _
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega

private theorem birthLaunch_targets {lower base childEntry : ℕ}
    (regs : List (Bool × ℕ)) (placed : lower ≤ base) (child : lower ≤ childEntry) :
    ∀ op ∈ schedulerBirthLaunchCode base childEntry regs, SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerBirthLaunchCode,birthInstallCode,birthDirectoryCode,birthAllocateSlotCode,birthSelectSlotCode,birthHeadCode,birthHeadSelectCode,
    birthMountCode,birthStartChildCode,initializeLedgerHeadCode,resetStoreLogCode]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals first | exact birthCode_targets (by omega) | exact directRelocate_targets (by omega) _ |
    exact relocatedCore_targets (by omega) _ | exact restoreRegisters_targets _ _ _ (by omega) | trivial


private theorem scratchInstruction_targets (lower : ℕ) (op : ArithmeticInstruction) :
    SchedulerTargetsAtLeast lower (.core (scratchPackedInstruction op)) := by
  cases op <;> trivial

private theorem scratchBlock_targets (lower : ℕ) (code : List ArithmeticInstruction) :
    ∀ op ∈ (code.map scratchPackedInstruction).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  simp only [List.forall_mem_map,scratchInstruction_targets,implies_true]

private theorem eraseLedger_targets {lower base : ℕ} (placed : lower ≤ base) :
    ∀ op ∈ (eraseLedgerOutputCode base).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  dsimp only [eraseLedgerOutputCode,eraseLedgerPrepareCode,placeCode,scratchPackedDelete,unlinkLedgerRowCode]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals first | exact relocatedCore_targets (by omega) _ | exact scratchBlock_targets _ _ | trivial

private theorem appendLedger_targets {lower base : ℕ} (placed : lower ≤ base) :
    ∀ op ∈ (appendLedgerOutputCode base).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  dsimp only [appendLedgerOutputCode,packedRowInput,placeCode,scratchPackedInsert,linkLedgerRowCode]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals first | exact relocatedCore_targets (by omega) _ | exact scratchBlock_targets _ _ | trivial

private theorem retire_targets {lower base dispatch : ℕ} (placed : lower ≤ base)
    (next : lower ≤ dispatch) :
    ∀ op ∈ schedulerRetireCode base dispatch, SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerRetireCode,schedulerRetireLoopCode,retireHeadTest,schedulerContinueFrameCode]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact selectPiece_targets (by omega)
    | exact coreAt_targets (by omega) _
    | exact eraseLedger_targets (by omega)
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega


private theorem indexedRow_targets {lower base next : ℕ} (placed : lower ≤ base) (resume : lower ≤ next) :
    ∀ op ∈ (reconcileIndexedRowCode base next).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  dsimp only [reconcileIndexedRowCode,reconcileRowPointer,reconcileRowInit,reconcileRowSelect,
    readIndexedRow,projectCachedRowCode,readContextRowCode,relocateKernel]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact relocatedCore_targets (by omega) _
    | exact eraseLedger_targets (by omega)
    | exact appendLedger_targets (by omega)
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega

private theorem reconcile_targets {lower base dispatch : ℕ} (placed : lower ≤ base)
    (next : lower ≤ dispatch) :
    ∀ op ∈ (schedulerReconcileCode base dispatch).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  dsimp only [schedulerReconcileCode,readReconcileHead,relocateKernel]
  (simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons, List.not_mem_nil,false_implies,implies_true,and_true,true_and]; repeat' apply And.intro)
  all_goals
    first
    | trivial
    | exact childHeight_targets (by omega)
    | exact relocatedCore_targets (by omega) _
    | exact indexedRow_targets (by omega) (by omega)
    | omega
    | simp only [SchedulerTargetsAtLeast] <;> omega



private theorem programEntryChecked_schedulerCallback_targets_after_entry (base dispatch : ℕ) (regs : List (Bool × ℕ))
    (advance : base < dispatch) :
    ∀ op ∈ (schedulerParkCode base regs).map OnlineInstruction.core ++
      (schedulerReconcileCode (base+14*regs.length+24) dispatch).map OnlineInstruction.core,
      SchedulerTargetsAtLeast (base+1) op := by
  intro op member
  rcases List.mem_append.mp member with park | reconcile
  · obtain ⟨instruction,inside,rfl⟩ := List.mem_map.mp park
    rw [schedulerParkCode,List.mem_append] at inside
    rcases inside with saved | metadata
    · cases regs with
      | nil => simp [saveChildRegistersCode] at saved
      | cons reg tail =>
        obtain ⟨bank,r⟩ := reg
        rw [saveChildRegistersCode,List.mem_append] at saved
        rcases saved with first | later
        · obtain ⟨raw,rawMember,rfl⟩ := List.mem_map.mp first
          rw [registerStoreCode,List.mem_append] at rawMember
          rcases rawMember with setupMember | memory
          · cases bank <;>
              simp [registerStorePrelude,List.mem_cons] at setupMember <;>
              rcases setupMember with rfl | rfl | rfl | rfl <;> trivial
          · obtain ⟨op,_,rfl⟩ := List.mem_map.mp memory
            cases op <;> simp [relocateBranch,SchedulerTargetsAtLeast] <;> omega
        · exact saveRegisters_targets _ _ _ (by omega) _ (List.mem_map.mpr ⟨_,later,rfl⟩)
    · obtain ⟨raw,rawMember,rfl⟩ := List.mem_map.mp metadata
      rw [metadataCode,List.mem_append] at rawMember
      rcases rawMember with address | transfer
      · simp only [metadataAddressCode,List.mem_cons,List.not_mem_nil,or_false] at address
        rcases address with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      · simp only [metadataTransfers,List.mem_flatMap] at transfer
        obtain ⟨r,_,ins⟩ := transfer
        simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at ins
        rcases ins with rfl | rfl <;> trivial
  · exact reconcile_targets (by omega) (by omega) op reconcile

private theorem programEntryChecked_schedulerDecompositionCallback_targets_after_entry
    (base dispatch : ℕ) (regs : List (Bool × ℕ)) (advance : base < dispatch) :
    ∀ op ∈ schedulerDecompositionCallback base dispatch regs, SchedulerTargetsAtLeast (base+1) op := by
  intro op member
  simp only [schedulerDecompositionCallback,List.mem_append] at member
  rcases member with (park|frame)|jump
  · apply programEntryChecked_schedulerCallback_targets_after_entry base (base+1) regs (by omega)
    exact List.mem_append_left _ park
  · apply coreAt_targets (show base+1 ≤ base+((schedulerParkCode base regs).map OnlineInstruction.core).length by
      simp only [List.length_map,programEntryImported_schedulerParkCode_length]; omega) _ op frame
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at jump
    rcases jump with rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;> omega

private theorem coordinator_targets {lower base childEntry : ℕ} (placed : lower ≤ base)
    (child : lower ≤ childEntry) (targets : List ℕ) (regs : List (Bool × ℕ))
    (returns : ∀ target ∈ targets, lower ≤ target) :
    ∀ op ∈ schedulerCoordinatorProgram base childEntry targets regs schedulerRetireHandler
      schedulerReconcileHandler, SchedulerTargetsAtLeast lower op := by
  simp only [schedulerCoordinatorProgram,schedulerCoordinatorLocations,schedulerRetireHandler,schedulerReconcileHandler,Bool.false_eq_true,
    if_false,List.append_nil,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨decompositionCallback_targets _ placed (by omega),
    editDispatch_targets (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
    retire_targets (by omega) (by omega)⟩,eraseCode_targets _ (by omega) (by omega)⟩,
    birthLaunch_targets _ (by omega) child⟩,publish_targets _ (by omega) (by omega)⟩,
    park_targets _ _ _ (by omega)⟩,reconcile_targets (by omega) (by omega)⟩,
    programEntryChecked_schedulerResume_targets _ _ _ (by omega) returns⟩

private theorem normalized_coordinator_targets {lower base childEntry : ℕ} (placed : lower ≤ base)
    (child : lower ≤ childEntry) (targets : List ℕ) (regs : List (Bool × ℕ))
    (returns : ∀ target ∈ targets, lower ≤ target) :
    ∀ op ∈ schedulerCoordinatorProgram base childEntry targets regs schedulerRetireHandler
      schedulerReconcileHandler true, SchedulerTargetsAtLeast lower op := by
  simp only [schedulerCoordinatorProgram,schedulerCoordinatorLocations,schedulerRetireHandler,schedulerReconcileHandler,if_true,
    List.map_append,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨decompositionCallback_targets _ placed (by omega),
    editDispatch_targets (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
    retire_targets (by omega) (by omega)⟩,eraseCode_targets _ (by omega) (by omega)⟩,
    birthLaunch_targets _ (by omega) child⟩,publish_targets _ (by omega) (by omega)⟩,
    park_targets _ _ _ (by omega)⟩,reconcile_targets (by omega) (by omega)⟩,
    programEntryChecked_schedulerResume_targets _ _ _ (by omega) returns⟩,
    framePrepass_targets (by omega) (by omega) (by omega),
    frameReplay_targets (by omega) (by omega) (by omega) (by omega)⟩

private theorem normalizedBernsteinScheduler_withArena (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      bernsteinSchedulerProgram C K samplingK d decomposer true := by
  unfold bernsteinSchedulerProgram
  let sampler := configurableAdditiveProgram 2000 2001
  let regs := schedulerRegisters decomposer sampler
  obtain ⟨continuation,entry⟩ := programEntryImported_scheduledUnweightedProgram_withArena C K samplingK d decomposer
    sampler regs schedulerRetireHandler schedulerReconcileHandler true (by
      dsimp only
      intro op member
      rcases List.mem_append.mp member with boot|coordinator
      · exact programEntryImported_schedulerBoot_targets _ _ _ (by omega) op boot
      · apply normalized_coordinator_targets (by omega) (by omega) _ regs _ op coordinator
        intro target inside
        have safe := programEntryImported_schedulerReturnTargets_after_front _ _ _ _ inside
        omega)
  exact ⟨continuation,entry⟩

private theorem programEntryChecked_bernsteinScheduler_withArena (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool) :
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      bernsteinSchedulerProgram C K samplingK d decomposer normalize := by
  cases normalize with
  | true => exact normalizedBernsteinScheduler_withArena C K samplingK d decomposer
  | false =>
    unfold bernsteinSchedulerProgram
    apply programEntryImported_scheduledUnweightedProgram_withArena
    dsimp only
    intro op member
    rcases List.mem_append.mp member with boot|coordinator
    · exact programEntryImported_schedulerBoot_targets _ _ _ (by omega) op boot
    · apply coordinator_targets (by omega) (by omega) _ _ _ op coordinator
      intro target inside
      have safe := programEntryImported_schedulerReturnTargets_after_front _ _ _ _ inside
      omega

private theorem programEntryChecked_bernsteinScheduler_entry (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool) :
    ∃ dense, unweightedSchedulerProgram dense = bernsteinSchedulerProgram C K samplingK d decomposer normalize := by
  obtain ⟨continuation,entry⟩ := programEntryChecked_bernsteinScheduler_withArena C K samplingK d decomposer normalize
  exact ⟨denseSchedulerWithArena C K d continuation,entry⟩

private theorem programEntryImported_schedulerProgram_coordinator_split : (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    ∃ pre : OnlineProgram, pre.length = front.length+schedulerBodyLength decomp+schedulerBodyLength child ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild = pre++coordinator) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem programEntryImported_schedulerBootCode_length : (∀ (base K entry : ℕ),
    (schedulerBootCode base K entry).length = 80) :=
  scheduler_start_layout_specifications.2.2.1

private theorem programEntryChecked_bernsteinScheduler_coordinator_le_length (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    let child := configurableAdditiveProgram 2000 2001
    let start := schedulerInitializedPrefix C K d
    let entry := start.length+(schedulerBootCode 0 samplingK 0).length
    entry+schedulerBodyLength decomposer+schedulerBodyLength child ≤
      (bernsteinSchedulerProgram C K samplingK d decomposer true).length := by
  dsimp only
  let child := configurableAdditiveProgram 2000 2001
  let start := schedulerInitializedPrefix C K d
  let entry := start.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode start.length samplingK entry
  let pieceEntry := entry+schedulerBodyLength decomposer
  let regs := schedulerRegisters decomposer child
  let code := schedulerCoordinatorProgram (pieceEntry+schedulerBodyLength child) pieceEntry
    (schedulerReturnTargets entry decomposer child) regs schedulerRetireHandler schedulerReconcileHandler true
  let callbacks := schedulerCallbacks regs schedulerRetireHandler
  obtain ⟨pre,length,layout⟩ := programEntryImported_schedulerProgram_coordinator_split (start++boot)
    decomposer child code callbacks.1 callbacks.2
  change pieceEntry+schedulerBodyLength child ≤
    (schedulerProgram (start++boot) decomposer child code callbacks.1 callbacks.2).length
  rw [layout,List.length_append,length,List.length_append]
  have bootSize : boot.length = (schedulerBootCode 0 samplingK 0).length := by
    simp only [boot,programEntryImported_schedulerBootCode_length]
  rw [bootSize]
  exact Nat.le_add_right _ _

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (lower base : ℕ) (targets : List ℕ) (placed : lower ≤ base)
    (inside : ∀ target ∈ targets, lower ≤ target),
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ))
    (advance : base < dispatch),
    ∀ op ∈ (schedulerParkCode base regs).map OnlineInstruction.core ++
      (schedulerReconcileCode (base+14*regs.length+24) dispatch).map OnlineInstruction.core,
      SchedulerTargetsAtLeast (base+1) op) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)) (advance : base < dispatch),
    ∀ op ∈ schedulerDecompositionCallback base dispatch regs, SchedulerTargetsAtLeast (base+1) op) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool),
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      bernsteinSchedulerProgram C K samplingK d decomposer normalize) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool),
    ∃ dense, unweightedSchedulerProgram dense = bernsteinSchedulerProgram C K samplingK d decomposer normalize) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let start := schedulerInitializedPrefix C K d
    let entry := start.length+(schedulerBootCode 0 samplingK 0).length
    entry+schedulerBodyLength decomposer+schedulerBodyLength child ≤
      (bernsteinSchedulerProgram C K samplingK d decomposer true).length) ∧
  (∀ {lower base finish remove erase birth : ℕ}
    (placed : lower ≤ base) (endTarget : lower ≤ finish) (removeTarget : lower ≤ remove)
    (eraseTarget : lower ≤ erase) (birthTarget : lower ≤ birth),
    ∀ op ∈ (schedulerEditDispatchCode base finish remove erase birth).map OnlineInstruction.core,
      SchedulerTargetsAtLeast lower op) :=
  ⟨@programEntryChecked_schedulerResume_targets, @programEntryChecked_schedulerCallback_targets_after_entry, @programEntryChecked_schedulerDecompositionCallback_targets_after_entry, @programEntryChecked_bernsteinScheduler_withArena, @programEntryChecked_bernsteinScheduler_entry, @programEntryChecked_bernsteinScheduler_coordinator_le_length, @editDispatch_targets⟩

#print axioms solution
