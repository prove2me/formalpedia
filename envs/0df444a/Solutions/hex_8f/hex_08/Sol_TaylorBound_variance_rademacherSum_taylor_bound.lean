-- Prove2me | solution 1 for TaylorBound.variance_rademacherSum_taylor_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:32.932803+00:00
-- url     : https://prove2.me/submissions/2d5aed49-b3a4-4fdd-b1a4-2d4395b76331

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_ad.hex_39.Thm_TaylorBound_secondDerivBound_nonneg
import Theorems.hex_8b.hex_8e.Thm_TaylorBound_firstDerivBound_nonneg
import Theorems.hex_b3.hex_ed.Thm_TaylorBound_firstDerivBound_spec
import Theorems.hex_a1.hex_ff.Thm_TaylorBound_taylor_diff_abs_bound
import Theorems.hex_bf.hex_5d.Thm_TaylorBound_integrable_deriv_sq
import Theorems.hex_c5.hex_52.Thm_TaylorBound_integrable_deriv_abs
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_f2.hex_ba.Thm_EfronSteinApp_coord_values_ae
import Theorems.hex_9c.hex_0c.Thm_EfronSteinApp_integrable_sq_of_bounded
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd
import Theorems.hex_10.hex_c4.Thm_EfronSteinApp_variance_rademacherSum_efronStein


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    variance (fun x : RademacherSpace n => f (rademacherSumProd n x)) (rademacherProductMeasure n) ≤
    ∫ x, (deriv f (rademacherSumProd n x))^2 ∂(rademacherProductMeasure n) +
    4 * secondDerivBound f hf / Real.sqrt n *
      ∫ x, |deriv f (rademacherSumProd n x)| ∂(rademacherProductMeasure n) +
    4 * (secondDerivBound f hf)^2 / n := by
  let K := secondDerivBound f hf
  let μ := rademacherProductMeasure n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have hK_nonneg := secondDerivBound_nonneg hf

  -- Start with the Efron-Stein bound
  have hES := variance_rademacherSum_efronStein n f hf

  -- Use taylor_diff_abs_bound to bound the difference squared
  -- |f(a⁺) - f(a⁻)| ≤ (2/√n)|f'(S)| + 4K/n
  -- So (f(a⁺) - f(a⁻))² ≤ ((2/√n)|f'(S)| + 4K/n)²

  -- For any x with x 0 ∈ {1, -1}, we have the bound
  have hbound : ∀ᵐ x ∂μ, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ≤
      (2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n)^2 := by
    have hae := coord_values_ae n 0
    filter_upwards [hae] with x hx
    have h := taylor_diff_abs_bound n hf x hx
    have h_nonneg : (0 : ℝ) ≤ |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| := abs_nonneg _
    calc (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2
        = |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)|^2 := (sq_abs _).symm
      _ ≤ (2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n)^2 := by
          apply sq_le_sq' _ h
          linarith [h_nonneg]

  -- Bound the integral
  calc variance (fun x => f (rademacherSumProd n x)) μ
      ≤ (n : ℝ) / 4 * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂μ := hES
    _ ≤ (n : ℝ) / 4 * ∫ x, (2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n)^2 ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg n) (by norm_num))
        apply integral_mono_ae
        · -- Integrability of LHS
          obtain ⟨C, hC⟩ := hf.bounded
          apply integrable_sq_of_bounded (C := 2 * C)
          · apply AEStronglyMeasurable.sub
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).add
                  ((measurable_const.sub (measurable_pi_apply 0)).div measurable_const)).aemeasurable
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).sub
                  ((measurable_const.add (measurable_pi_apply 0)).div measurable_const)).aemeasurable
          · linarith [hC 0, norm_nonneg (f 0)]
          · filter_upwards with x
            calc ‖f (aPlusProd n 0 x) - f (aMinusProd n 0 x)‖
                ≤ ‖f (aPlusProd n 0 x)‖ + ‖f (aMinusProd n 0 x)‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hC _) (hC _)
              _ = 2 * C := by ring
        · -- Integrability of RHS: (a + b)² where a, b are bounded
          let C' := firstDerivBound f hf
          have hC' := firstDerivBound_spec hf
          have hC'_nonneg := firstDerivBound_nonneg hf
          apply integrable_sq_of_bounded (C := 2 * C' / Real.sqrt n + 4 * K / n)
          · apply AEStronglyMeasurable.add
            · apply AEStronglyMeasurable.mul aestronglyMeasurable_const
              exact (continuous_abs.comp (deriv_continuous_of_compactlySupported hf)).aestronglyMeasurable.comp_aemeasurable
                (measurable_rademacherSumProd n).aemeasurable
            · exact aestronglyMeasurable_const
          · apply add_nonneg
            · apply div_nonneg (mul_nonneg (by norm_num) hC'_nonneg) (le_of_lt hsqrt_pos)
            · apply div_nonneg (mul_nonneg (by norm_num) hK_nonneg) (Nat.cast_nonneg n)
          · filter_upwards with x
            have h1 : |deriv f (rademacherSumProd n x)| ≤ C' := hC' _
            calc ‖2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n‖
                = |2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n| := Real.norm_eq_abs _
              _ = 2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| + 4 * K / n := by
                  apply abs_of_nonneg
                  apply add_nonneg
                  · apply mul_nonneg (div_nonneg (by norm_num) (le_of_lt hsqrt_pos)) (abs_nonneg _)
                  · apply div_nonneg (mul_nonneg (by norm_num) hK_nonneg) (Nat.cast_nonneg n)
              _ ≤ 2 / Real.sqrt n * C' + 4 * K / n := by
                  apply add_le_add
                  · apply mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) (le_of_lt hsqrt_pos))
                  · exact le_refl _
              _ = 2 * C' / Real.sqrt n + 4 * K / n := by ring
        · exact hbound
    _ = (n : ℝ) / 4 * ∫ x, (4 / n * (deriv f (rademacherSumProd n x))^2 +
          2 * (2 / Real.sqrt n) * |deriv f (rademacherSumProd n x)| * (4 * K / n) +
          (4 * K / n)^2) ∂μ := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        have h_deriv_sq : |deriv f (rademacherSumProd n x)|^2 = (deriv f (rademacherSumProd n x))^2 :=
          sq_abs _
        have hsqrt_inv_sq : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
          rw [inv_pow, hsqrt_sq]
        ring_nf
        rw [← h_deriv_sq, hsqrt_inv_sq]
        ring
    _ = (n : ℝ) / 4 * (∫ x, 4 / n * (deriv f (rademacherSumProd n x))^2 ∂μ +
          ∫ x, 16 * K / (Real.sqrt n * n) * |deriv f (rademacherSumProd n x)| ∂μ +
          ∫ x, 16 * K^2 / n^2 ∂μ) := by
        congr 1
        rw [← integral_add, ← integral_add]
        · apply integral_congr_ae
          filter_upwards with x
          ring
        · apply Integrable.add
          · apply Integrable.const_mul (integrable_deriv_sq n hf)
          · apply Integrable.const_mul (integrable_deriv_abs n hf)
        · exact integrable_const _
        · apply Integrable.const_mul (integrable_deriv_sq n hf)
        · apply Integrable.const_mul (integrable_deriv_abs n hf)
    _ = (n : ℝ) / 4 * (4 / n * ∫ x, (deriv f (rademacherSumProd n x))^2 ∂μ +
          16 * K / (Real.sqrt n * n) * ∫ x, |deriv f (rademacherSumProd n x)| ∂μ +
          16 * K^2 / n^2) := by
        congr 1
        have h1 : ∫ x, 4 / ↑n * (deriv f (rademacherSumProd n x))^2 ∂μ =
            4 / ↑n * ∫ x, (deriv f (rademacherSumProd n x))^2 ∂μ := by
          simp_rw [← smul_eq_mul, MeasureTheory.integral_smul]
        have h2 : ∫ x, 16 * K / (Real.sqrt n * ↑n) * |deriv f (rademacherSumProd n x)| ∂μ =
            16 * K / (Real.sqrt n * ↑n) * ∫ x, |deriv f (rademacherSumProd n x)| ∂μ := by
          simp_rw [← smul_eq_mul, MeasureTheory.integral_smul]
        have h3 : ∫ (x : RademacherSpace n), 16 * K ^ 2 / ↑n ^ 2 ∂μ = 16 * K ^ 2 / ↑n ^ 2 := by
          rw [integral_const]
          simp [Measure.real_def, measure_univ, ENNReal.toReal_one]
        rw [h1, h2, h3]
    _ = ∫ x, (deriv f (rademacherSumProd n x))^2 ∂μ +
          4 * K / Real.sqrt n * ∫ x, |deriv f (rademacherSumProd n x)| ∂μ +
          4 * K^2 / n := by
        field_simp
        ring
end TaylorBound
