-- Prove2me | solution 1 for Malliavin.BrownianIteratedConstruction.inner_brownianWickPowerLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:29:53.043951+00:00
-- url     : https://prove2.me/submissions/7f62e6c6-825b-478f-ba4e-881eeb99d9ed

import Definitions.hex_da.hex_ba.Def_Malliavin_GaussianHermite
import Definitions.hex_9f.hex_29.Def_Malliavin_BrownianPolynomialHermite
import Definitions.hex_ac.hex_87.Def_Malliavin_BrownianWickIsometry
import Theorems.hex_87.hex_8f.Thm_Malliavin_BrownianIteratedConstruction_map_stepSum_eq_gaussianReal
import Theorems.hex_1a.hex_83.Thm_Malliavin_BrownianIteratedConstruction_brownianPositiveTowerLI_single
import Theorems.hex_71.hex_e2.Thm_Malliavin_BrownianIteratedConstruction_brownianSimplexIntegralLI_apply
import Theorems.hex_29.hex_c0.Thm_Malliavin_BrownianIteratedConstruction_coeFn_brownianWickPowerLp
import Theorems.hex_0a.hex_16.Thm_Malliavin_BrownianIteratedConstruction_integral_varianceHermite_mul_centeredGaussian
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
import Theorems.hex_61.hex_5d.Thm_Malliavin_hasGaussianLaw_stepSum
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
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin Malliavin.BrownianIteratedConstruction
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [BorelSpace W]
    [SecondCountableTopology W] [IsGaussian P]
namespace Malliavin.BrownianIteratedConstruction
theorem _root_.solution (hB : IsPreBrownianReal B P)
    (v : ℝ≥0 →₀ ℝ) (m n : ℕ) :
    inner ℝ (brownianWickPowerLp hB v m) (brownianWickPowerLp hB v n) =
      if m = n then m.factorial * (‖stepToLp v‖ ^ 2) ^ m else 0 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    (∫ w, inner ℝ (brownianWickPowerLp hB v m w)
        (brownianWickPowerLp hB v n w) ∂P) =
        ∫ w, (varianceHermite (‖stepToLp v‖ ^ 2) m).eval (stepSum B v w) *
          (varianceHermite (‖stepToLp v‖ ^ 2) n).eval (stepSum B v w) ∂P := by
      apply integral_congr_ae
      filter_upwards [coeFn_brownianWickPowerLp hB v m,
        coeFn_brownianWickPowerLp hB v n] with w hm hn
      rw [hm, hn]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    _ = ∫ x, (varianceHermite (‖stepToLp v‖ ^ 2) m).eval x *
          (varianceHermite (‖stepToLp v‖ ^ 2) n).eval x ∂P.map (stepSum B v) := by
      symm
      rw [integral_map (hasGaussianLaw_stepSum hB v).aemeasurable (by fun_prop)]
    _ = ∫ x, (varianceHermite (‖stepToLp v‖ ^ 2) m).eval x *
          (varianceHermite (‖stepToLp v‖ ^ 2) n).eval x
          ∂gaussianReal 0 (‖stepToLp v‖₊ ^ 2) := by
      rw [map_stepSum_eq_gaussianReal hB v]
    _ = if m = n then m.factorial * (‖stepToLp v‖ ^ 2) ^ m else 0 := by
      have hvariance : ((↑(‖stepToLp v‖₊ ^ 2) : ℝ)) = ‖stepToLp v‖ ^ 2 := by
        simp
      have horth :=
        integral_varianceHermite_mul_centeredGaussian (‖stepToLp v‖₊ ^ 2) m n
      rw [hvariance] at horth
      exact horth
end Malliavin.BrownianIteratedConstruction
