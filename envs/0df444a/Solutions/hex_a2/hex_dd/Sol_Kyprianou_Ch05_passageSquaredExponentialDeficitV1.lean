-- Prove2me | solution 1 for Kyprianou.Ch05.passageSquaredExponentialDeficitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:01:43.578796+00:00
-- url     : https://prove2.me/submissions/72c24708-5348-44ee-9861-63433b25db72

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Lower bound for the squared exponential deficit on the Levy tail. -/
theorem solution (s v eps : Real) (heps : 0 < eps) (hsv : eps ≤ s*v) :
    (1-Real.exp (-eps)) ^ 2 ≤ (1-Real.exp (-(s*v))) ^ 2 := by
  have he : Real.exp (-(s*v)) ≤ Real.exp (-eps) :=
    Real.exp_le_exp.mpr (neg_le_neg hsv)
  have hlt : Real.exp (-eps) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos heps)
  have h1 : 0 ≤ 1-Real.exp (-eps) := sub_nonneg.mpr hlt.le
  have h2 : 1-Real.exp (-eps) ≤ 1-Real.exp (-(s*v)) := sub_le_sub_left he 1
  exact (sq_le_sq₀ h1 (h1.trans h2)).2 h2
