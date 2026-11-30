-- Prove2me | solution 1 for LeastSquares.l1ShiftedClass_param_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:49:14.828104+00:00
-- url     : https://prove2.me/submissions/f988647f-2fee-4521-9658-131655790229

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Theorems.hex_21.hex_6d.Thm_LeastSquares_l1norm_add_le
import Theorems.hex_54.hex_da.Thm_LeastSquares_l1norm_neg


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {h : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hh : h ∈ l1ShiftedClass d R θ_star) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      h = fun x => @inner ℝ _ _ Δ x := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hh
  use θ - θ_star
  constructor
  · have hsub : θ - θ_star = θ + (-θ_star) := sub_eq_add_neg θ θ_star
    calc l1norm (θ - θ_star) = l1norm (θ + (-θ_star)) := by rw [hsub]
      _ ≤ l1norm θ + l1norm (-θ_star) := l1norm_add_le _ _
      _ = l1norm θ + l1norm θ_star := by rw [l1norm_neg]
      _ ≤ R + R := add_le_add hθ_norm hθ_star
      _ = 2 * R := by ring
  · exact hθ_eq
end LeastSquares
