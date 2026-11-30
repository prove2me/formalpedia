-- Prove2me | solution 1 for Kisage.theorem5_no_overwrite_drift_deleted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:34:51.161798+00:00
-- url     : https://prove2.me/submissions/00f8e18f-7b9e-4937-8972-7201d4375ae0

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Theorems.hex_c8.hex_ce.Thm_Kisage_buildEnvOp_not_authorized
import Theorems.hex_83.hex_62.Thm_Kisage_buildMetadataCandidate_not_authorized
import Theorems.hex_e8.hex_a7.Thm_Kisage_buildOwnershipUpdate_not_authorized
import Theorems.hex_4e.hex_48.Thm_Kisage_authorizeSelection_eq_authorized

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode) (desired : Value) (e : OwnerEntry)
    (hDecl : inp.declared = some desired)
    (hOwner : (planPath inp mode).recovery.virtualOwner = some e)
    (hObs : inp.obs = .absent) :
    (planPath inp mode).envOp = none ∧
    (planPath inp mode).metadataCandidate = none ∧
    (planPath inp mode).ownershipUpdate = none := by
  have hNotCand : (planPath inp mode).selection ≠ .candidate := by
    change selectModeKind (planPath inp mode).stateClass mode ≠ .candidate
    unfold planPath at hOwner ⊢
    dsimp only at hOwner ⊢
    rw [hDecl, hOwner, hObs]
    unfold classifyPath
    cases inp.overlap with
    | retiredCreatedOverlap | foreignConflict => cases mode <;> simp [selectModeKind]
    | retiredModifiedPendingRelease =>
      by_cases hM : (e.manager != inp.actor) = true
      · cases mode <;> simp [hM, selectModeKind]
      · by_cases hP : (e.pending.isSome || (inp.hasUnresolvedSelfPending || (pureRecoverPath inp.actor inp.owner .absent inp.anc inp.granted).unresolved)) = true <;>
          cases mode <;> simp [hM, hP, selectModeKind]
    | none =>
      by_cases hM : (e.manager != inp.actor) = true
      · cases mode <;> simp [hM, selectModeKind]
      · by_cases hP : e.pending.isSome = true
        · cases mode <;> simp [hM, hP, selectModeKind]
        · by_cases hUnkProt : (isObservationUnknown .absent inp.anc || isProtectedStructure .absent inp.anc) = true <;>
            cases mode <;> simp [hM, hP, hUnkProt, selectModeKind]
  have hNotAuth : (planPath inp mode).decision ≠ .authorized := by
    intro hDec
    have hUnres : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved = false := by
      by_cases hU : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved = true
      · unfold planPath at hDec
        simp [hU] at hDec
      · exact Bool.eq_false_iff.mpr hU
    have hAuthSel : authorizeSelection (planPath inp mode).selection (planPath inp mode).requiredPerms inp.granted = .authorized := by
      unfold planPath at hDec ⊢
      simpa [hUnres] using hDec
    have ⟨hCand, _⟩ := authorizeSelection_eq_authorized (planPath inp mode).selection (planPath inp mode).requiredPerms inp.granted hAuthSel
    exact hNotCand hCand
  exact ⟨
    buildEnvOp_not_authorized inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotAuth,
    buildMetadataCandidate_not_authorized inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotAuth,
    buildOwnershipUpdate_not_authorized inp.path inp.actor (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotAuth⟩
end Kisage
