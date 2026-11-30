-- Prove2me | solution 1 for BernoulliLSI.entropy_le_half_gradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:44.443315+00:00
-- url     : https://prove2.me/submissions/48cbdb5d-4e19-43d7-a34c-40a1e80b0a1f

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
import Theorems.hex_d5.hex_7f.Thm_BernoulliLSI_avg_twoPointEntropyCoord_le
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_21.hex_43.Thm_BernoulliLSI_han_inequality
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
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    LogSobolev.entropy (bernoulliUniform n) (fun ε => (h ε)^2) ≤
    (1/2) * ∫ ε, gradientNormSq n h ε ∂(bernoulliUniform n) := by
  calc LogSobolev.entropy (bernoulliUniform n) (fun ε => (h ε)^2)
      ≤ ∑ j : Fin n, ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform n) := by
        exact han_inequality h
    _ ≤ ∑ j : Fin n, ∫ ε, (h ε - h (flipCoord j ε))^2 / 2 ∂(bernoulliUniform n) := by
        apply Finset.sum_le_sum
        intro j _
        exact avg_twoPointEntropyCoord_le j h
    _ = ∫ ε, ∑ j : Fin n, (h ε - h (flipCoord j ε))^2 / 2 ∂(bernoulliUniform n) := by
        rw [← integral_finsetSum]
        intro j _
        exact Integrable.of_finite
    _ = ∫ ε, (∑ j : Fin n, (h ε - h (flipCoord j ε))^2) / 2 ∂(bernoulliUniform n) := by
        congr 1
        ext ε
        rw [Finset.sum_div]
    _ = (1/2) * ∫ ε, ∑ j : Fin n, (h ε - h (flipCoord j ε))^2 ∂(bernoulliUniform n) := by
        rw [← integral_const_mul]
        congr 1
        ext ε
        ring
    _ = (1/2) * ∫ ε, gradientNormSq n h ε ∂(bernoulliUniform n) := by
        rfl
end BernoulliLSI
