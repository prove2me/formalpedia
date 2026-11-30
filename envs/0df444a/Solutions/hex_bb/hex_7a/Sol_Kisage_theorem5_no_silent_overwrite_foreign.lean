-- Prove2me | solution 1 for Kisage.theorem5_no_silent_overwrite_foreign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:23.078347+00:00
-- url     : https://prove2.me/submissions/29f31390-6d2a-4883-b9a8-16fad9da79d3

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Theorems.hex_c8.hex_ce.Thm_Kisage_buildEnvOp_not_authorized
import Theorems.hex_e8.hex_a7.Thm_Kisage_buildOwnershipUpdate_not_authorized
import Theorems.hex_4e.hex_48.Thm_Kisage_authorizeSelection_eq_authorized

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode) (e : OwnerEntry)
    (hOwner : (planPath inp mode).recovery.virtualOwner = some e)
    (hForeign : (e.manager != inp.actor) = true) :
    (planPath inp mode).envOp = none ∧ (planPath inp mode).ownershipUpdate = none := by
  have hNotCand : (planPath inp mode).selection ≠ .candidate := by
    change selectModeKind (planPath inp mode).stateClass mode ≠ .candidate
    unfold planPath at hOwner ⊢
    dsimp only at hOwner ⊢
    rw [hOwner]
    unfold classifyPath
    cases inp.declared with
    | some _ => cases inp.overlap <;> cases mode <;> simp [hForeign, selectModeKind]
    | none => cases mode <;> simp [hForeign, selectModeKind]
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
    buildOwnershipUpdate_not_authorized inp.path inp.actor (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hNotAuth⟩
end Kisage
