-- Prove2me | solution 1 for GlobalTheory.FlagForm.bcForm_eq_blkForm_sub_toForm_pLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:42.505156+00:00
-- url     : https://prove2.me/submissions/c485874a-d32f-48bc-9df2-0ddf304628e6

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_e4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagForm
namespace GlobalTheory.FlagForm
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι) :
    (bcForm τ : FormPol ι N) = blkForm j τ - toForm (pLow j τ 1 : Pol ι N) := by
  have h1 : toForm (pLow j τ 1 : Pol ι N) =
      ∑ i : Fin N, if (i : ℕ) < j then rootForm (τ, i) else 0 := by
    simp only [toForm, pLow, map_sum, Finset.sum_filter, pow_one]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp [aeval_X]
  have h2 : toForm (pLow j τ 1 : Pol ι N) =
      (∑ a : Fin N, ∑ b : Fin N, if a < b ∧ (b : ℕ) < j then X (τ, a, b) else 0) -
      ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ (a : ℕ) < j then X (τ, a, b) else 0 := by
    rw [h1]
    simp only [rootForm]
    have : ∀ i : Fin N, (if (i : ℕ) < j then
        (∑ a : Fin N, (if a < i then (X (τ, a, i) : FormPol ι N) else 0) -
          ∑ b : Fin N, (if i < b then X (τ, i, b) else 0)) else 0) =
        (∑ a : Fin N, if a < i ∧ (i : ℕ) < j then X (τ, a, i) else 0) -
          ∑ b : Fin N, if i < b ∧ (i : ℕ) < j then X (τ, i, b) else 0 := by
      intro i
      split_ifs with hi
      · simp [hi]
      · simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, Finset.sum_comm]
  rw [h2]
  simp only [bcForm, blkForm]
  rw [eq_sub_iff_add_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hab : ((a : Fin N) < b) ↔ (a : ℕ) < b := Fin.lt_iff_val_lt_val
  by_cases h : a < b <;> by_cases hb : (b : ℕ) < j <;> by_cases ha : (a : ℕ) < j <;>
    simp [h, hb, ha] <;> omega
end GlobalTheory.FlagForm
