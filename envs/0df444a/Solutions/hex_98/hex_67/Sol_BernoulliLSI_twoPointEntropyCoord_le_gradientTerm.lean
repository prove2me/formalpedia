-- Prove2me | solution 1 for BernoulliLSI.twoPointEntropyCoord_le_gradientTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:26:33.098775+00:00
-- url     : https://prove2.me/submissions/5821be9a-823d-46f8-a077-7d80639e7d26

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
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_a5.hex_32.Thm_LogSobolev_rothaus_lemma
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
theorem _root_.solution {n : ℕ} (j : Fin n)
    (h : (Fin n → Bool) → ℝ) (ε : Fin n → Bool) :
    twoPointEntropyCoord j h ε ≤ (h ε - h (flipCoord j ε))^2 / 2 := by
  unfold twoPointEntropyCoord
  set a := (h ε)^2 with ha_def
  set b := (h (flipCoord j ε))^2 with hb_def
  have ha_nn : 0 ≤ a := sq_nonneg _
  have hb_nn : 0 ≤ b := sq_nonneg _
  by_cases ha_pos : 0 < a
  · by_cases hb_pos : 0 < b
    · -- Both positive: apply Rothaus lemma
      have hrothaus := LogSobolev.rothaus_lemma ha_pos hb_pos
      -- √a = |h(ε)| and √b = |h(flip ε)| (using sqrt_sq_eq_abs, no nonnegativity needed)
      have hsqrt_a : sqrt a = |h ε| := sqrt_sq_eq_abs (h ε)
      have hsqrt_b : sqrt b = |h (flipCoord j ε)| := sqrt_sq_eq_abs (h (flipCoord j ε))
      -- Use reverse triangle inequality: ||x| - |y|| ≤ |x - y|, then square both sides
      have h_rev_tri : (|h ε| - |h (flipCoord j ε)|)^2 ≤ (h ε - h (flipCoord j ε))^2 := by
        rw [sq_le_sq]
        exact abs_abs_sub_abs_le_abs_sub (h ε) (h (flipCoord j ε))
      calc (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2)
          ≤ (sqrt a - sqrt b)^2 / 2 := hrothaus
        _ = (|h ε| - |h (flipCoord j ε)|)^2 / 2 := by rw [hsqrt_a, hsqrt_b]
        _ ≤ (h ε - h (flipCoord j ε))^2 / 2 := by linarith [h_rev_tri]
    · -- b = 0
      have hb_zero : b = 0 := le_antisymm (not_lt.mp hb_pos) hb_nn
      simp only [hb_zero, add_zero, mul_zero, log_zero]
      by_cases ha_zero : a = 0
      · simp [ha_zero]; positivity
      · have h_lhs : a * log a / 2 - a / 2 * log (a / 2) = a / 2 * log 2 := by
          rw [log_div ha_zero (by norm_num : (2 : ℝ) ≠ 0)]
          ring
        rw [h_lhs]
        have h_flip_zero : h (flipCoord j ε) = 0 := sq_eq_zero_iff.mp hb_zero
        rw [h_flip_zero, sub_zero, sq]
        have hlog2_le : log 2 ≤ 1 := by
          have h1 : (2 : ℝ) < exp 1 := by
            have : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
            linarith
          have h2 : log 2 < log (exp 1) := log_lt_log (by norm_num : (0 : ℝ) < 2) h1
          simp only [log_exp] at h2
          linarith
        calc a / 2 * log 2 ≤ a / 2 * 1 := by nlinarith [hlog2_le, ha_nn]
          _ = a / 2 := by ring
          _ = h ε * h ε / 2 := by rw [ha_def]; ring_nf
  · -- a = 0
    have ha_zero : a = 0 := le_antisymm (not_lt.mp ha_pos) ha_nn
    simp only [ha_zero, zero_add, zero_mul, log_zero]
    by_cases hb_zero : b = 0
    · simp [hb_zero]; positivity
    · have h_lhs : b * log b / 2 - b / 2 * log (b / 2) = b / 2 * log 2 := by
        rw [log_div hb_zero (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      rw [h_lhs]
      have h_ε_zero : h ε = 0 := sq_eq_zero_iff.mp ha_zero
      rw [h_ε_zero, zero_sub, neg_sq]
      have hlog2_le : log 2 ≤ 1 := by
        have h1 : (2 : ℝ) < exp 1 := by
          have : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
          linarith
        have h2 : log 2 < log (exp 1) := log_lt_log (by norm_num : (0 : ℝ) < 2) h1
        simp only [log_exp] at h2
        linarith
      calc b / 2 * log 2 ≤ b / 2 * 1 := by nlinarith [hlog2_le, hb_nn]
        _ = b / 2 := by ring
        _ = h (flipCoord j ε) ^ 2 / 2 := by rw [hb_def]
end BernoulliLSI
