-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.setIntegral_add_right_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:43.413073+00:00
-- url     : https://prove2.me/submissions/bb57ab33-fb22-4962-b561-6f9ea3b521c2

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {g : ℕ} (M : Submodule ℤ (Fl g)) [Countable M.toAddSubgroup]
    {D : Set (Fl g)} (hD : IsAddFundamentalDomain M.toAddSubgroup D volume) (h : Fl g → ℂ)
    (hper : ∀ l ∈ M, ∀ x, h (x + l) = h x) (t : Fl g) :
    ∫ x in D, h (x + t) = ∫ x in D, h x := by
  have e1 : ∫ x in D, h (x + t) = ∫ x in (fun x => t + x) '' D, h x := by
    rw [(measurePreserving_add_left volume t).setIntegral_image_emb
      (measurableEmbedding_addLeft t) h D]
    simp only [add_comm]
  have e2 : (fun x => t + x) '' D = t +ᵥ D := rfl
  rw [e1, e2]
  refine (hD.vadd_of_comm t).setIntegral_eq hD (fun l x => ?_)
  rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
  exact hper l l.2 x
end GlobalTheory.TorsionForm.FlatAcyc
