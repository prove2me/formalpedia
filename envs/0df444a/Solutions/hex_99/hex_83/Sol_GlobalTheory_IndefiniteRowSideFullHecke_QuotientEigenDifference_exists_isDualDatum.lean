-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.exists_isDualDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:17:05.942266+00:00
-- url     : https://prove2.me/submissions/45c1ced6-e4b3-4584-bfa7-7c5230552ea8

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_resPair_apply
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_resPair_comm
import Theorems.hex_e7.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_resPair_perfect
import Theorems.hex_92.hex_b7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_coordFil_isFiltration
import Theorems.hex_52.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_coordFil_ann
import Theorems.hex_97.hex_13.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_finrank_filSpace_coordFil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
noncomputable section
variable {C : Type} [Field C] {w : Valuation C ℝ≥0}
namespace GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
theorem _root_.solution (a : Bool → w.valuationSubring) (h : a true ≠ a false) :
    IsDualDatum a (resPair a (1 + 1)) (coordFil a fun s => if s then 0 else 1)
        (coordFil a fun s => if s then 1 else 0) ∧
      ∀ s, Module.finrank C (filSpace (coordFil a fun s => if s then 0 else 1) s) = 1 := by
  have hκ : ∀ s : Bool, (if s then (0 : Fin 2) else 1) ≠ (if s then (1 : Fin 2) else 0) := by
    decide
  refine ⟨⟨coordFil_isFiltration a _, coordFil_isFiltration a _, fun x y => ?_,
    resPair_perfect a h _, fun y => ?_, fun x hx => coordFil_ann a h _ _ hκ x hx,
    fun y hy => ?_⟩, finrank_filSpace_coordFil a h _ _ hκ⟩
  · rw [resPair_apply, resPair_apply]
    exact Finset.sum_congr rfl fun i _ => by simp only [unif, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [resPair_comm a _ _ y]
    exact resPair_perfect a h _ y
  · simp only [resPair_comm a _ _ y]
    exact coordFil_ann a h _ _ (fun s => (hκ s).symm) y hy
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
