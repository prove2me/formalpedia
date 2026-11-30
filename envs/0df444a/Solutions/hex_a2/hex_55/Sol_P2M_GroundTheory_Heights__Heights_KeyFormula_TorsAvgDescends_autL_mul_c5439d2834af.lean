-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_mul_c5439d2834af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:43.11874+00:00
-- url     : https://prove2.me/submissions/51bbc05c-3b12-43d3-b5c3-19d5399f58d1

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_81.hex_91.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_smul_ca4139fdb5ff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution (N m : ℕ) (k l : Fin P.g → ℤ) (y : Fin P.g → ℂ) :
    P.autL N ((m : ℤ) • k) ((m : ℤ) • l) ((m : ℂ) • y) = P.autL (N * m ^ 2) k l y := by
  obtain ⟨j, hj⟩ := Int.even_mul_pred_self (m : ℤ)
  have hjC : (m : ℂ) * ((m : ℂ) - 1) = (j : ℂ) + j := by exact_mod_cast hj
  obtain ⟨A, hAd⟩ : ∃ A : ℤ, A = ∑ i, ((P.ch.ε i : ℕ) : ℤ) * l i := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℤ, B = ∑ i, k i * ((P.ch.ε' i : ℕ) : ℤ) := ⟨_, rfl⟩
  have hA : P.ch.a ⬝ᵥ intVec l = (A : ℂ) / 2 := by
    subst hAd; simp only [dotProduct, HalfChar.a, intVec]; push_cast
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have hB : intVec k ⬝ᵥ P.ch.b = (B : ℂ) / 2 := by
    subst hBd; simp only [dotProduct, HalfChar.b, intVec]; push_cast
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  unfold autL perFactor autFactor
  simp only [← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨N * j * (B - A), ?_⟩
  simp only [intVec_smul, mulVec_smul, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hA, hB]
  push_cast
  linear_combination ((Real.pi : ℂ) * I * N * ((B : ℂ) - A)) * hjC
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
