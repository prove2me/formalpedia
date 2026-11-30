-- Prove2me | solution 1 for Kisage.apply_then_prune_finite_convergence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:33.23413+00:00
-- url     : https://prove2.me/submissions/9c510601-dbb5-4e6c-aa2e-eaf29a4e607c

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    {path : PathID} {actor : ActorID} {inp : PathInput}
    (hLeaf : ReconcilableLeaf path actor inp) :
    let step1 := executeStableStep inp .apply
    let step2 := executeStableStep step1 .prune
    isMatchA step2.actor step2.declared step2.obs step2.owner = true ∧
    pathRank step2.actor step2.declared step2.obs step2.owner = 0 := by
  cases hLeaf with
  | applyReady hReady =>
    cases hReady with
    | unownedAbsent desired =>
      simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
            selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
            buildOwnershipUpdate, permRegular, permSetOwn, permNone,
            PermSet.allows, isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
    | unownedMatching desired =>
      simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
            selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
            buildOwnershipUpdate, permRegular, permOwn, permNone,
            PermSet.allows, isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
    | selfOwnedDeclared desired actual orig =>
      by_cases hEq : (actual == desired) = true
      · have hValEq : actual = desired := beq_iff_eq.mp hEq
        subst hValEq
        simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
              selectModePerms, authorizeSelection, buildEnvOp, buildMetadataCandidate,
              buildOwnershipUpdate, permNone,
              isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
      · simp only [Bool.not_eq_true] at hEq
        simp [hEq, executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
              selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
              buildOwnershipUpdate, permRegular, permSetOwn, permNone,
              PermSet.allows, isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
    | retiredModified val obs hKnown =>
      simp [hKnown, executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
            selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
            buildOwnershipUpdate, permRegular, permOwn, permNone,
            PermSet.allows, isMatchA, pathRank]
    | retiredCreatedAbsent val =>
      simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
            selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
            buildOwnershipUpdate, permRegular, permOwn, permNone,
            PermSet.allows, isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
  | retiredCreatedPresent val =>
    simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
          selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
          buildOwnershipUpdate, permRegular, permDeleteOwn, permNone,
          PermSet.allows, isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
end Kisage
