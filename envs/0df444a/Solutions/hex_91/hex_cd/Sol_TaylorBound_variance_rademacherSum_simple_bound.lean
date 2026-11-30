-- Prove2me | solution 1 for TaylorBound.variance_rademacherSum_simple_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:11.298164+00:00
-- url     : https://prove2.me/submissions/6af1b983-67cf-41cf-9102-4850dea87649

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_66.hex_81.Thm_TaylorBound_taylor_diff_abs_bound_simple
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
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
    (firstDerivBound f hf)^2 := by
  let C' := firstDerivBound f hf
  let μ := rademacherProductMeasure n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)

  -- Start with the Efron-Stein bound
  have hES := variance_rademacherSum_efronStein n f hf

  calc variance (fun x => f (rademacherSumProd n x)) μ
      ≤ (n : ℝ) / 4 * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂μ := hES
    _ ≤ (n : ℝ) / 4 * ∫ _, (2 * C' / Real.sqrt n)^2 ∂μ := by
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
        · exact integrable_const _
        · filter_upwards with x
          have h := taylor_diff_abs_bound_simple n hf x
          have h_nonneg : (0 : ℝ) ≤ |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| := abs_nonneg _
          have h_bound : |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤ 2 * C' / Real.sqrt n := h
          calc (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2
              = |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)|^2 := (sq_abs _).symm
            _ ≤ (2 * C' / Real.sqrt n)^2 := by
                apply sq_le_sq' _ h_bound
                linarith [h_nonneg]
    _ = (n : ℝ) / 4 * ((2 * C')^2 / n) := by
        rw [integral_const]
        have hμ_real_univ : μ.real univ = 1 := by
          rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
        simp only [smul_eq_mul, hμ_real_univ, one_mul, div_pow, hsqrt_sq]
    _ = C'^2 := by field_simp; ring
end TaylorBound
