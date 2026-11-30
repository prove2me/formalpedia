-- Prove2me | solution 1 for GaussianMeasure.integral_id_gaussianReal_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:32.662142+00:00
-- url     : https://prove2.me/submissions/d20d36cd-1fc2-4f4e-9f54-5f1e5f248e32

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (v : NNReal) : ∫ x, x ∂(gaussianReal 0 v) = 0 := by
  by_cases hv : v = 0
  · simp [hv, gaussianReal_zero_var]
  · -- Use symmetry: gaussianReal 0 v is symmetric under x ↦ -x
    have h_symm : (gaussianReal 0 v).map ((-1 : ℝ) * ·) = gaussianReal 0 v := by
      have := gaussianReal_map_const_mul (μ := 0) (v := v) (-1)
      simp only [neg_one_mul, neg_zero, neg_one_sq] at this
      convert this using 2
      · ext x; ring
      · simp only [NNReal.mk_one, one_mul]
    -- So ∫ x, x = ∫ y, (-y) = -∫ y, y, hence both are 0
    have h_neg : ∫ x, x ∂(gaussianReal 0 v) = -(∫ y, y ∂(gaussianReal 0 v)) := by
      calc ∫ x, x ∂(gaussianReal 0 v)
          = ∫ y, ((-1 : ℝ) * y) ∂((gaussianReal 0 v).map ((-1 : ℝ) * ·)) := by
            rw [integral_map (measurable_const_mul _).aemeasurable
                (measurable_const_mul _).aestronglyMeasurable]
            simp only [neg_one_mul, neg_neg]
        _ = ∫ y, ((-1 : ℝ) * y) ∂(gaussianReal 0 v) := by rw [h_symm]
        _ = -(∫ y, y ∂(gaussianReal 0 v)) := by
            simp only [neg_one_mul]
            exact integral_neg (fun y => y)
    linarith
end GaussianMeasure
