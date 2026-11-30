-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.kernelDifferenceSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:10.63592+00:00
-- url     : https://prove2.me/submissions/5d9607cd-3184-48ed-8cbc-d687a8e3f63c

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- The positive difference of the tilted and discounted exponentials splits into two nonnegative increments. -/
theorem solution
    (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) :
    ENNReal.ofReal (Real.exp (a*z)-Real.exp (-b*z)) =
      ENNReal.ofReal (Real.exp (a*z)-1) +
        ENNReal.ofReal (1-Real.exp (-b*z)) := by
  have h₁ : 0 ≤ Real.exp (a*z)-1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ha hz.le))
  have h₂ : 0 ≤ 1-Real.exp (-b*z) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz.le))
  rw [← ENNReal.ofReal_add h₁ h₂]
  congr 1
  ring
