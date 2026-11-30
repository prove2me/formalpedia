-- Prove2me | solution 1 for GaussianMeasure.linear_tail_bound_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:29.559283+00:00
-- url     : https://prove2.me/submissions/d1e5d8da-08f6-4f08-804f-55fc8dcbe87d

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_3f.hex_9a.Thm_GaussianMeasure_linear_cgf_bound_stdGaussianPi
import Theorems.hex_33.hex_aa.Thm_GaussianMeasure_integrable_exp_mul_linear_stdGaussianPi
import Theorems.hex_01.hex_cc.Thm_chernoff_bound_subGaussian


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (u : ℝ) (hu : 0 < u)
    (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n {w | u ≤ ∑ i, a i * w i}).toReal ≤
      exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
  -- Use chernoff_bound_subGaussian with σ = √(Σ aᵢ²)
  have hσ : 0 < Real.sqrt (∑ i, (a i)^2) := Real.sqrt_pos.mpr ha
  have h_cgf : ∀ t, cgf (fun w => ∑ i, a i * w i) (stdGaussianPi n) t ≤
      t^2 * (Real.sqrt (∑ i, (a i)^2))^2 / 2 := linear_cgf_bound_stdGaussianPi a
  have h_int : ∀ t, Integrable (fun w => exp (t * ∑ i, a i * w i)) (stdGaussianPi n) :=
    integrable_exp_mul_linear_stdGaussianPi a
  have h_bound := chernoff_bound_subGaussian hσ hu h_cgf h_int
  -- Simplify: √(Σaᵢ²)² = Σaᵢ²
  simp only [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h_bound
  exact h_bound
end GaussianMeasure
