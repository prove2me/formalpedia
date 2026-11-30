-- Prove2me | solution 1 for integrableOn_sqrt_d_times_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:31.484999+00:00
-- url     : https://prove2.me/submissions/ba60c425-eb67-40ea-b1e0-e28ccd1413db

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_2c.hex_0f.Thm_integrableOn_sqrt_neg_log

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution (d : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u => Real.sqrt d * (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have h_Ioo_finite : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h_const_int : MeasureTheory.IntegrableOn
      (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log 3))
      (Set.Ioo (0 : ℝ) 1) volume :=
    MeasureTheory.integrableOn_const h_Ioo_finite
  have h_sqrt_int : MeasureTheory.IntegrableOn
      (fun u => Real.sqrt d * Real.sqrt (-Real.log u)) (Set.Ioo (0 : ℝ) 1) volume := by
    apply MeasureTheory.Integrable.const_mul
    exact integrableOn_sqrt_neg_log
  simp_rw [mul_add]
  exact MeasureTheory.Integrable.add h_const_int h_sqrt_int
