-- Prove2me | solution 1 for Kisage.apply_single_step_clears_apply_work
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:30.30464+00:00
-- url     : https://prove2.me/submissions/4ffb5110-96c0-4915-967c-7b7fdcd6a1d2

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
    (hReady : ApplyReadyLeaf path actor inp) :
    let after := executeStableStep inp .apply
    isMatchA after.actor after.declared after.obs after.owner = true ∧
    pathRank after.actor after.declared after.obs after.owner = 0 := by
  cases hReady with
  | unownedAbsent desired =>
    simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
          selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
          buildOwnershipUpdate, permRegular, permSetOwn, PermSet.allows, isObservationUnknown,
          isProtectedStructure, isMatchA, pathRank]
  | unownedMatching desired =>
    simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
          selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
          buildOwnershipUpdate, permRegular, permOwn, PermSet.allows, isObservationUnknown,
          isProtectedStructure, isMatchA, pathRank]
  | selfOwnedDeclared desired actual orig =>
    by_cases hEq : (actual == desired) = true
    · have hValEq : actual = desired := beq_iff_eq.mp hEq
      subst hValEq
      simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
            selectModePerms, authorizeSelection, buildEnvOp, buildMetadataCandidate,
            buildOwnershipUpdate, permNone, isObservationUnknown,
            isProtectedStructure, isMatchA, pathRank]
    · simp only [Bool.not_eq_true] at hEq
      simp [hEq, executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
            selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
            buildOwnershipUpdate, permRegular, permSetOwn, PermSet.allows, isObservationUnknown,
            isProtectedStructure, isMatchA, pathRank]
  | retiredModified val obs hKnown =>
    simp [hKnown, executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
          selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
          buildOwnershipUpdate, permRegular, permOwn, PermSet.allows, isMatchA, pathRank]
  | retiredCreatedAbsent val =>
    simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
          selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
          buildOwnershipUpdate, permRegular, permOwn, PermSet.allows, isObservationUnknown,
          isProtectedStructure, isMatchA, pathRank]
end Kisage
