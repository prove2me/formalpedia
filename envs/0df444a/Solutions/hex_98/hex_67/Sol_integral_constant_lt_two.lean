-- Prove2me | solution 1 for integral_constant_lt_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:47.954064+00:00
-- url     : https://prove2.me/submissions/3cf5b389-4081-446e-a66b-db1b7f649b2a

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_a2.hex_cf.Thm_integral_constant_bound
import Theorems.hex_f4.hex_72.Thm_sqrt_log3_plus_sqrt_pi_div_2_lt_two

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) < 2 := by
  calc ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))
      ≤ Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 := integral_constant_bound
      _ < 2 := sqrt_log3_plus_sqrt_pi_div_2_lt_two
