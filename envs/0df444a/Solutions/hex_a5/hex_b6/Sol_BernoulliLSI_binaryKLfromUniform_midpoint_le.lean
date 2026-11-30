-- Prove2me | solution 1 for BernoulliLSI.binaryKLfromUniform_midpoint_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:14:32.781333+00:00
-- url     : https://prove2.me/submissions/a8d1cb4f-aec4-48c9-8e46-8f853a7f5291

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_53.hex_cd.Thm_BernoulliLSI_binaryKLfromUniform_convexOn
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {p₀ p₁ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) :
    binaryKLfromUniform ((p₀ + p₁) / 2) ≤
    (binaryKLfromUniform p₀ + binaryKLfromUniform p₁) / 2 := by
  have hconv := binaryKLfromUniform_convexOn
  have h12 : (0 : ℝ) ≤ 1/2 := by norm_num
  have h12' : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hmid_eq : (1/2 : ℝ) * p₀ + 1/2 * p₁ = (p₀ + p₁) / 2 := by ring
  have hkey := hconv.2 hp₀ hp₁ h12 h12 h12'
  simp only [smul_eq_mul, hmid_eq] at hkey
  calc binaryKLfromUniform ((p₀ + p₁) / 2)
      ≤ (1/2) * binaryKLfromUniform p₀ + (1/2) * binaryKLfromUniform p₁ := hkey
    _ = (binaryKLfromUniform p₀ + binaryKLfromUniform p₁) / 2 := by ring
end BernoulliLSI
