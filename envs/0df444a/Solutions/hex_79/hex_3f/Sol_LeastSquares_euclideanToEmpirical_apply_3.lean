-- Prove2me | solution 3 for LeastSquares.euclideanToEmpirical_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:50.365037+00:00
-- url     : https://prove2.me/submissions/afb5120b-a1c3-48e1-8276-59d5568286fa

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanToEmpirical n v i = v i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold euclideanToEmpirical; first | rfl | simp_all | ring | omega | grind | aesop)
