-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpFormulaCutoff.exists_globalBound_cutoffFun_u2082__p2m_749cad79fcd6
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:00:50.773721+00:00
-- url     : https://prove2.me/submissions/b521fafa-a476-437a-a529-5fbe701ec5aa

import Definitions.hex_f7.hex_67.Def_LevyStochCalc_Ito_CutoffGlobalBounds_F000
import Theorems.hex_85.hex_55.Thm_LevyStochCalc_Ito_JumpFormula_exists_bound_on_box
open Filter Topology
namespace LevyStochCalc.Ito.JumpFormulaCutoff
open LevyStochCalc.Ito.JumpFormula
variable {n : ℕ} {u : ℝ → (Fin n → ℝ) → ℝ}
theorem _root_.solution (hu : ContDiff ℝ 2 (Function.uncurry u)) {R : ℝ}
    (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s x, |timeDeriv (cutoffFun₂ u R) s x| ≤ K) ∧
      (∀ s x i, |gradient (cutoffFun₂ u R) s x i| ≤ K) ∧
      (∀ s x i j, |hessian (cutoffFun₂ u R) s x i j| ≤ K) := by
  obtain ⟨K, hK0, hKt, hKg, hKh⟩ :=
    exists_bound_on_box (contDiff_uncurry_cutoffFun₂ hu R) (-(2 * R)) (2 * R) (2 * R)
  refine ⟨K, hK0, fun s x => ?_, fun s x i => ?_, fun s x i j => ?_⟩
  · by_cases hz : 2 * R < ‖((s, x) : ℝ × (Fin n → ℝ))‖
    · rw [timeDeriv_cutoffFun₂_eq_zero hR hz, abs_zero]
      exact hK0
    · have hz' : ‖((s, x) : ℝ × (Fin n → ℝ))‖ ≤ 2 * R := not_lt.mp hz
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz'
      exact hKt s x (abs_le.mp hz'.1) hz'.2
  · by_cases hz : 2 * R < ‖((s, x) : ℝ × (Fin n → ℝ))‖
    · rw [gradient_cutoffFun₂_eq_zero hR hz i, abs_zero]
      exact hK0
    · have hz' : ‖((s, x) : ℝ × (Fin n → ℝ))‖ ≤ 2 * R := not_lt.mp hz
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz'
      exact hKg s x (abs_le.mp hz'.1) hz'.2 i
  · by_cases hz : 2 * R < ‖((s, x) : ℝ × (Fin n → ℝ))‖
    · rw [hessian_cutoffFun₂_eq_zero hR hz i j, abs_zero]
      exact hK0
    · have hz' : ‖((s, x) : ℝ × (Fin n → ℝ))‖ ≤ 2 * R := not_lt.mp hz
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz'
      exact hKh s x (abs_le.mp hz'.1) hz'.2 i j
end LevyStochCalc.Ito.JumpFormulaCutoff
