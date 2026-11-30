-- Prove2me | solution 1 for BernoulliLSI.gradient_eq_sum_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:02.187625+00:00
-- url     : https://prove2.me/submissions/7b7c9021-de9e-4389-8dff-8fa89b06a00a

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
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_20.hex_5d.Thm_BernoulliLSI_toRademacher_flipCoord
import Theorems.hex_4c.hex_b8.Thm_BernoulliLSI_rademacherSumProd_flip_eq_shifted
import Theorems.hex_6a.hex_2e.Thm_BernoulliLSI_measurable_toRademacher
import Theorems.hex_42.hex_8e.Thm_BernoulliLSI_continuous_rademacherSumProd
import Theorems.hex_d1.hex_b6.Thm_BernoulliLSI_bernoulliUniform_map_toRademacher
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


attribute [local simp] BernoulliLSI.jensenGap_self

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
open EfronSteinApp GaussianPoincare
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ε, gradientNormSq n (fun ε' => f (rademacherSumProd n (toRademacher ε'))) ε
      ∂(bernoulliUniform n) =
    ∑ j : Fin n, ∫ x, (f (rademacherSumProd n x) - f (rademacherSumShifted n j x))^2
      ∂(rademacherProductMeasure n) := by
  -- Step 1: Expand gradientNormSq
  simp only [gradientNormSq]
  -- Step 2: Exchange integral and sum (integral of sum = sum of integrals for finite sums)
  rw [integral_finsetSum Finset.univ (fun j _ => Integrable.of_finite)]
  -- Step 3: For each term, show the integrand is the same after using flip-to-shifted correspondence
  congr 1
  ext j
  have hflip : ∀ ε, rademacherSumProd n (toRademacher (flipCoord j ε)) =
                   rademacherSumShifted n j (toRademacher ε) := by
    intro ε
    rw [toRademacher_flipCoord]
    apply rademacherSumProd_flip_eq_shifted
    -- Need to show toRademacher ε j = 1 ∨ toRademacher ε j = -1
    unfold toRademacher signValue
    simp only [ite_eq_left_iff, ite_eq_right_iff]
    by_cases h : ε j
    · left; simp [h]
    · right; simp [h]
  -- Rewrite the integrand
  have heq : ∀ ε, (f (rademacherSumProd n (toRademacher ε)) -
                  f (rademacherSumProd n (toRademacher (flipCoord j ε))))^2 =
                 (f (rademacherSumProd n (toRademacher ε)) -
                  f (rademacherSumShifted n j (toRademacher ε)))^2 := by
    intro ε; rw [hflip]
  simp_rw [heq]
  -- Step 4: Transfer integral from bernoulliUniform to rademacherProductMeasure
  -- Use bernoulliUniform_map_toRademacher and integral_map (in symmetric form)
  symm
  rw [← bernoulliUniform_map_toRademacher]
  -- The integrand is continuous, hence AEStronglyMeasurable
  have hcont_sum : Continuous (rademacherSumProd n) := continuous_rademacherSumProd n
  have hcont_shifted : Continuous (rademacherSumShifted n j) := by
    unfold rademacherSumShifted
    apply Continuous.sub hcont_sum
    apply Continuous.div_const
    exact continuous_const.mul (continuous_apply j)
  have hcont_integrand : Continuous (fun x => (f (rademacherSumProd n x) -
                                               f (rademacherSumShifted n j x))^2) := by
    apply Continuous.pow
    apply Continuous.sub (hf.comp hcont_sum) (hf.comp hcont_shifted)
  rw [integral_map measurable_toRademacher.aemeasurable hcont_integrand.aestronglyMeasurable]
end BernoulliLSI
