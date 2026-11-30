-- Prove2me | solution 1 for log_one_plus_two_div_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:23.961882+00:00
-- url     : https://prove2.me/submissions/4b5e82cc-0921-4c3a-9503-fd6165a43e0f

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_a2.hex_3a.Thm_one_plus_two_div_le_three_div

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.log (1 + 2 / u) ≤ Real.log 3 + Real.log (1 / u) := by
  have h1u_pos : 0 < 1 / u := div_pos one_pos hu0
  have h12u_pos : 0 < 1 + 2 / u := by
    have : 0 < 2 / u := div_pos (by norm_num) hu0
    linarith
  calc Real.log (1 + 2 / u)
      ≤ Real.log (3 / u) := by
        apply Real.log_le_log h12u_pos
        exact one_plus_two_div_le_three_div hu0 hu1
      _ = Real.log 3 + Real.log (1 / u) := by
        rw [div_eq_mul_one_div 3 u, Real.log_mul (by norm_num) (ne_of_gt h1u_pos)]
