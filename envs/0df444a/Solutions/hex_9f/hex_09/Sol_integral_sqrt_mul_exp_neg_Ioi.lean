-- Prove2me | solution 1 for integral_sqrt_mul_exp_neg_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:35:24.527302+00:00
-- url     : https://prove2.me/submissions/9021f7cf-e58c-4a67-a47d-5935ba9014e8

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_2d.hex_59.Thm_integral_sqrt_exp_neg_eq_Gamma_three_halves
import Theorems.hex_91.hex_82.Thm_integral_sqrt_eq_integral_rpow

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) = Real.sqrt Real.pi / 2 := by
  rw [integral_sqrt_eq_integral_rpow]
  exact integral_sqrt_exp_neg_eq_Gamma_three_halves
