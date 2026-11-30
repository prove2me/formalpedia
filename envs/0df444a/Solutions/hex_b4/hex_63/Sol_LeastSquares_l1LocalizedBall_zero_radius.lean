-- Prove2me | solution 1 for LeastSquares.l1LocalizedBall_zero_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:51.256051+00:00
-- url     : https://prove2.me/submissions/de0386be-d20f-4d04-964e-bef00f21a739

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {h : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hh : h ∈ l1LocalizedBall d R 0 θ_star x) :
    empiricalNorm n (fun i => h (x i)) = 0 := by
  obtain ⟨_, h_norm⟩ := hh
  exact le_antisymm h_norm (empiricalNorm_nonneg n _)
end LeastSquares
