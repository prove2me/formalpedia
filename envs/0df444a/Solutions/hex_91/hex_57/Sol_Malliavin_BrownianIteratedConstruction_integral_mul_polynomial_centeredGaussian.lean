-- Prove2me | solution 1 for Malliavin.BrownianIteratedConstruction.integral_mul_polynomial_centeredGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:18:08.391306+00:00
-- url     : https://prove2.me/submissions/fe070afb-2e8b-4434-b2c8-4dc37d4749b1

import Definitions.hex_db.hex_d0.Def_Malliavin_BrownianHermite
import Mathlib.Probability.Distributions.Gaussian.Real
import Definitions.hex_da.hex_ba.Def_Malliavin_GaussianHermite
import Theorems.hex_f0.hex_ee.Thm_Malliavin_BrownianIteratedConstruction_integral_pow_succ_centeredGaussian
import Theorems.hex_9e.hex_3d.Thm_Malliavin_BrownianIteratedConstruction_integrable_polynomial_centeredGaussian
import Theorems.hex_1a.hex_83.Thm_Malliavin_BrownianIteratedConstruction_brownianPositiveTowerLI_single
import Theorems.hex_71.hex_e2.Thm_Malliavin_BrownianIteratedConstruction_brownianSimplexIntegralLI_apply
import Theorems.hex_40.hex_2e.Thm_Malliavin_BrownianIteratedConstruction_polynomialFamilyLinearMap_X_pow
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_8f.hex_d5.Thm_Malliavin_bestNaturalItoIntegrand_centeredNaturalItoIntegral
import Theorems.hex_28.hex_ac.Thm_Malliavin_centeredNaturalItoEquiv_apply
import Theorems.hex_ea.hex_fb.Thm_Malliavin_centeredNaturalItoIntegralIsometry_apply
import Theorems.hex_3c.hex_d9.Thm_Malliavin_centeredPartL2_coe
import Theorems.hex_43.hex_1f.Thm_Malliavin_centeredWienerIntegral_coe
import Theorems.hex_af.hex_0d.Thm_Malliavin_elementaryBrownianCoefficientCLM_apply
import Theorems.hex_ad.hex_c9.Thm_Malliavin_elementaryBrownianValueLinear_apply
import Theorems.hex_74.hex_a6.Thm_Malliavin_elementaryPredictableCoefficientCLM_apply
import Theorems.hex_ed.hex_87.Thm_Malliavin_expectationL2_wienerIntegral
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianPositiveTowerLI_single
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianSimplexIntegralLI_apply
attribute [local simp] Malliavin.BrownianIteratedConstruction.polynomialFamilyLinearMap_X_pow
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.density_zero
attribute [local simp] Malliavin.CameronMartin.expectationMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.translated_zero
attribute [local simp] Malliavin.bestNaturalItoIntegrand_centeredNaturalItoIntegral
attribute [local simp] Malliavin.centeredNaturalItoEquiv_apply
attribute [local simp] Malliavin.centeredNaturalItoIntegralIsometry_apply
attribute [local simp] Malliavin.centeredPartL2_coe
attribute [local simp] Malliavin.centeredWienerIntegral_coe
attribute [local simp] Malliavin.elementaryBrownianCoefficientCLM_apply
attribute [local simp] Malliavin.elementaryBrownianValueLinear_apply
attribute [local simp] Malliavin.elementaryPredictableCoefficientCLM_apply
attribute [local simp] Malliavin.expectationL2_wienerIntegral
attribute [local simp] Malliavin.mem_symmetricSubmodule



set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
open Malliavin Malliavin.BrownianIteratedConstruction
namespace Malliavin.BrownianIteratedConstruction
theorem _root_.solution (variance : ℝ≥0) (p : Polynomial ℝ) :
    (∫ x : ℝ, x * p.eval x ∂gaussianReal 0 variance) =
      (variance : ℝ) * ∫ x : ℝ, p.derivative.eval x ∂gaussianReal 0 variance := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have hxp : Integrable (fun x : ℝ ↦ x * p.eval x)
          (gaussianReal 0 variance) := by
        refine (integrable_polynomial_centeredGaussian variance
          (Polynomial.X * p)).congr <| Filter.Eventually.of_forall fun x ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
      have hxq : Integrable (fun x : ℝ ↦ x * q.eval x)
          (gaussianReal 0 variance) := by
        refine (integrable_polynomial_centeredGaussian variance
          (Polynomial.X * q)).congr <| Filter.Eventually.of_forall fun x ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
      simp only [Polynomial.eval_add, mul_add, Polynomial.derivative_add]
      rw [integral_add hxp hxq,
        integral_add (integrable_polynomial_centeredGaussian variance p.derivative)
          (integrable_polynomial_centeredGaussian variance q.derivative), hp, hq]
      ring
  | monomial n a =>
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      calc
        (∫ x : ℝ, x * (a * x ^ n) ∂gaussianReal 0 variance) =
            a * ∫ x : ℝ, x ^ (n + 1) ∂gaussianReal 0 variance := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with x
          rw [pow_succ]
          ring
        _ = a * ((variance : ℝ) * n *
            ∫ x : ℝ, x ^ (n - 1) ∂gaussianReal 0 variance) := by
          rw [integral_pow_succ_centeredGaussian]
        _ = (variance : ℝ) *
            ∫ x : ℝ, a * n * x ^ (n - 1) ∂gaussianReal 0 variance := by
          rw [integral_const_mul]
          ring
end Malliavin.BrownianIteratedConstruction
