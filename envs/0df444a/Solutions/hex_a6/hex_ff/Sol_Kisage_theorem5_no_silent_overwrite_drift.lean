-- Prove2me | solution 1 for Kisage.theorem5_no_silent_overwrite_drift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:34:48.815802+00:00
-- url     : https://prove2.me/submissions/35e3f12f-ccbb-4d38-bb34-fa6cbf51aa9c

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Theorems.hex_c8.hex_ce.Thm_Kisage_buildEnvOp_not_authorized
import Theorems.hex_e8.hex_a7.Thm_Kisage_buildOwnershipUpdate_not_authorized
import Theorems.hex_21.hex_eb.Thm_Kisage_buildEnvOp_none_of_undeclared_not_delete
import Theorems.hex_4e.hex_48.Thm_Kisage_authorizeSelection_eq_authorized

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode) (e : OwnerEntry) (actual : Value)
    (hOwner : (planPath inp mode).recovery.virtualOwner = some e)
    (hSelf : (e.manager != inp.actor) = false)
    (hNoPend : e.pending = none)
    (hObs : inp.obs = .presentLeaf actual)
    (hDrift : (actual != e.lastApplied) = true) :
    (planPath inp mode).envOp = none ∧
    ((inp.declared.isSome = true ∨ e.origin = .created) → (planPath inp mode).ownershipUpdate = none) := by
  have hNotEq : (actual == e.lastApplied) = false := by
    rw [bne_iff_ne] at hDrift
    exact beq_eq_false_iff_ne.mpr hDrift
  have hCase : (inp.declared.isSome = true ∨ e.origin = .created) →
      (planPath inp mode).selection ≠ .candidate := by
    intro hCond
    change selectModeKind (planPath inp mode).stateClass mode ≠ .candidate
    unfold planPath at hOwner ⊢
    dsimp only at hOwner ⊢
    rw [hOwner, hObs]
    unfold classifyPath
    cases hDecl : inp.declared with
    | some _ =>
      cases inp.overlap with
      | retiredCreatedOverlap | foreignConflict => cases mode <;> simp [selectModeKind]
      | retiredModifiedPendingRelease =>
        by_cases hU : (inp.hasUnresolvedSelfPending || (pureRecoverPath inp.actor inp.owner (Observed.presentLeaf actual) inp.anc inp.granted).unresolved) = true <;>
          cases mode <;> simp [hSelf, hNoPend, hU, selectModeKind]
      | none =>
        by_cases hUnkProt : (isObservationUnknown (.presentLeaf actual) inp.anc || isProtectedStructure (.presentLeaf actual) inp.anc) = true <;>
          cases mode <;> simp [hSelf, hNoPend, hUnkProt, hDrift, selectModeKind]
    | none =>
      simp [hDecl] at hCond
      by_cases hOv : (inp.overlap == .retiredCreatedOverlap) = true
      · cases mode <;> simp [hSelf, hNoPend, hCond, hOv, selectModeKind]
      · by_cases hAnom : (isObservationUnknown (.presentLeaf actual) inp.anc || isProtectedStructure (.presentLeaf actual) inp.anc || (inp.overlap == .foreignConflict)) = true <;>
          cases mode <;> simp [hSelf, hNoPend, hCond, hOv, hAnom, hNotEq, selectModeKind]
  have hNotAuthOfCond : (inp.declared.isSome = true ∨ e.origin = .created) → (planPath inp mode).decision ≠ .authorized := by
    intro hCond hDec
    have hNotCand := hCase hCond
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
  refine ⟨?_, ?_⟩
  · by_cases hCond : inp.declared.isSome = true ∨ e.origin = .created
    · exact buildEnvOp_not_authorized inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs (hNotAuthOfCond hCond)
    · have hDeclNone : inp.declared = none := by
        cases hD : inp.declared with
        | none => rfl
        | some _ => exact False.elim (hCond (Or.inl (by simp [hD])))
      have hOrigMod : e.origin = .modified := by
        cases hO : e.origin with
        | modified => rfl
        | created => exact False.elim (hCond (Or.inr hO))
      have hActNotDel : (planPath inp mode).action ≠ .deleteLeaf := by
        change selectModeAction (planPath inp mode).stateClass ≠ .deleteLeaf
        unfold planPath at hOwner ⊢
        dsimp only at hOwner ⊢
        rw [hDeclNone, hOwner, hObs]
        unfold classifyPath
        by_cases hU : isObservationUnknown (.presentLeaf actual) inp.anc = true <;>
          simp [hSelf, hNoPend, hOrigMod, hU, selectModeAction]
      change buildEnvOp inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs = none
      rw [hDeclNone]
      exact buildEnvOp_none_of_undeclared_not_delete inp.path (planPath inp mode).decision (planPath inp mode).action (planPath inp mode).recovery.virtualOwner inp.obs hActNotDel
  · intro hCond
    exact buildOwnershipUpdate_not_authorized inp.path inp.actor (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs (hNotAuthOfCond hCond)
end Kisage
