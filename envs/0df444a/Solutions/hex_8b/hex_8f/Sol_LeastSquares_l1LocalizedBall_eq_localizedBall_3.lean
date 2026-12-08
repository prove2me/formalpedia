-- Prove2me | solution 3 for LeastSquares.l1LocalizedBall_eq_localizedBall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:39.784692+00:00
-- url     : https://prove2.me/submissions/5d3b3c3d-e796-4e21-bfee-8c2cf08174b4

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (d : ℕ) (R δ : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    l1LocalizedBall d R δ θ_star x = localizedBall (l1ShiftedClass d R θ_star) δ x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold l1LocalizedBall; try unfold localizedBall; try unfold l1ShiftedClass; first | rfl | omega | ring | norm_num | simp_all | grind)
