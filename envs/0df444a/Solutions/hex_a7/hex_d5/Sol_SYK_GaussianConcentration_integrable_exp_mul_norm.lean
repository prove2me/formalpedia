-- Prove2me | solution 1 for SYK.GaussianConcentration.integrable_exp_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:49.206635+00:00
-- url     : https://prove2.me/submissions/fe94e4f4-ea56-48d0-acc5-e6dfcd500ecc

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι => Real.exp (c * ‖x‖))
      (standardGaussianMeasureOnEuclidean ι) := by
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq
    (standardGaussianMeasureOnEuclidean ι)
  refine (hint.const_mul (Real.exp (c ^ 2 / (4 * C)))).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h : 0 ≤ C * (‖x‖ - c / (2 * C)) ^ 2 := by positivity
  have hC' : C ≠ 0 := hC.ne'
  calc c * ‖x‖ = C * ‖x‖ ^ 2 + c ^ 2 / (4 * C) - C * (‖x‖ - c / (2 * C)) ^ 2 := by
        field_simp
        ring
    _ ≤ c ^ 2 / (4 * C) + C * ‖x‖ ^ 2 := by linarith
end SYK.GaussianConcentration
