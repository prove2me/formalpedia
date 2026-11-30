-- Prove2me | solution 1 for Kisage.theorem4_unknown_safety
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:11.909813+00:00
-- url     : https://prove2.me/submissions/a996ec26-dbf5-4d83-b7f8-3922e33db81e

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Theorems.hex_c8.hex_ce.Thm_Kisage_buildEnvOp_not_authorized
import Theorems.hex_83.hex_62.Thm_Kisage_buildMetadataCandidate_not_authorized
import Theorems.hex_e8.hex_a7.Thm_Kisage_buildOwnershipUpdate_not_authorized
import Theorems.hex_4e.hex_48.Thm_Kisage_authorizeSelection_eq_authorized
import Theorems.hex_de.hex_65.Thm_Kisage_classifyPath_unknown_not_candidate

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode)
    (hUnk : isObservationUnknown inp.obs inp.anc = true) :
    (planPath inp mode).recovery.authorized = false ∧
    (planPath inp mode).recovery.virtualOwner = inp.owner ∧
    (planPath inp mode).envOp = none ∧
    (planPath inp mode).metadataCandidate = none ∧
    (planPath inp mode).ownershipUpdate = none := by
  have hRec : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).authorized = false ∧
              (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner = inp.owner := by
    unfold pureRecoverPath classifyPendingIntent
    cases inp.owner with
    | none => simp
    | some e =>
      by_cases hM : (e.manager != inp.actor) = true
      · simp [hM]
      · simp only [Bool.not_eq_true] at hM
        cases hP : e.pending <;> simp [hM, hP, hUnk]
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
    exact classifyPath_unknown_not_candidate
      inp.actor inp.declared inp.obs inp.anc
      (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner
      inp.overlap
      (inp.hasUnresolvedSelfPending || (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved)
      mode hUnk hCand
  exact ⟨hRec.1, hRec.2,
    buildEnvOp_not_authorized inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotAuth,
    buildMetadataCandidate_not_authorized inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotAuth,
    buildOwnershipUpdate_not_authorized inp.path inp.actor (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotAuth⟩
end Kisage
