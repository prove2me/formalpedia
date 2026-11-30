-- Prove2me | solution 1 for BernoulliLSI.twoPointEntropyCoord_condMeanSqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:29.184459+00:00
-- url     : https://prove2.me/submissions/c7be1a16-7768-46b3-b390-784250db4806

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
import Theorems.hex_b2.hex_c9.Thm_BernoulliLSI_twoPointEnt_midpoint_convex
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
theorem _root_.solution {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    twoPointEntropyCoord j (condMeanSqrt h) ε' ≤
    (twoPointEntropyCoord j (sliceTrue h) ε' + twoPointEntropyCoord j (sliceFalse h) ε') / 2 := by
  -- Use joint convexity of twoPointEnt
  unfold twoPointEntropyCoord
  set a₀ := (sliceTrue h ε')^2 with ha₀
  set a₁ := (sliceTrue h (flipCoord j ε'))^2 with ha₁
  set b₀ := (sliceFalse h ε')^2 with hb₀
  set b₁ := (sliceFalse h (flipCoord j ε'))^2 with hb₁
  have ha₀_nn : 0 ≤ a₀ := sq_nonneg _
  have ha₁_nn : 0 ≤ a₁ := sq_nonneg _
  have hb₀_nn : 0 ≤ b₀ := sq_nonneg _
  have hb₁_nn : 0 ≤ b₁ := sq_nonneg _
  -- condMeanSqrt h ε' squared equals (a₀ + b₀)/2
  have hcond_sq : (condMeanSqrt h ε')^2 = (a₀ + b₀) / 2 := by
    unfold condMeanSqrt
    simp only [div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 2)]
    have hsum_nn : 0 ≤ (h (Fin.snoc ε' true))^2 + (h (Fin.snoc ε' false))^2 := by positivity
    rw [sq_sqrt hsum_nn]
    simp only [sliceTrue, sliceFalse] at ha₀ hb₀
    rw [← ha₀, ← hb₀]
  have hcond_flip_sq : (condMeanSqrt h (flipCoord j ε'))^2 = (a₁ + b₁) / 2 := by
    unfold condMeanSqrt
    simp only [div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 2)]
    have hsum_nn : 0 ≤ (h (Fin.snoc (flipCoord j ε') true))^2 +
                       (h (Fin.snoc (flipCoord j ε') false))^2 := by positivity
    rw [sq_sqrt hsum_nn]
    simp only [sliceTrue, sliceFalse] at ha₁ hb₁
    rw [← ha₁, ← hb₁]
  rw [hcond_sq, hcond_flip_sq]
  -- Now apply twoPointEnt_midpoint_convex
  have h_conv := twoPointEnt_midpoint_convex a₀ b₀ a₁ b₁ ha₀_nn hb₀_nn ha₁_nn hb₁_nn
  -- h_conv: twoPointEnt ((a₀+b₀)/2) ((a₁+b₁)/2) ≤ (twoPointEnt a₀ a₁ + twoPointEnt b₀ b₁) / 2
  change twoPointEnt ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ≤
    (twoPointEnt a₀ a₁ + twoPointEnt b₀ b₁) / 2
  exact h_conv
end BernoulliLSI
