-- Prove2me | solution 1 for GlobalTheory.LogDisc.lintegral_ball_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:22.649878+00:00
-- url     : https://prove2.me/submissions/a055bda0-2a55-470d-beb3-1955d4238b40

import Mathlib
import Definitions.hex_96.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularityBallIntegralBound
import Theorems.hex_3f.hex_5f.Thm_GlobalTheory_LogDisc_integral_neg_two_mul_mul_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.LogDisc
open Real Set
open scoped ENNReal
namespace GlobalTheory.LogDisc
theorem _root_.solution {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ x in Metric.ball (0:ℂ) R, ENNReal.ofReal (max 0 (-Real.log (‖x‖ ^ 2))) ≤
      ENNReal.ofReal (Real.pi * R ^ 2 * (1 - 2 * Real.log R)) := by
  set G : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (-2 * (s * Real.log s)) with hG
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have h1 : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 •
      (Metric.ball (0 : ℂ) R).indicator
        (fun x => ENNReal.ofReal (max 0 (-Real.log (‖x‖ ^ 2)))) (Complex.polarCoord.symm p) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        (Iio R).indicator G p.1 * (fun _ : ℝ => (1 : ℝ≥0∞)) p.2 := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases hpr : p.1 < R
    · have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hn]; exact hpr
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show p.1 ∈ Iio R from hpr),
        smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hp1.le, hG, hn]
      congr 1
      have hl : Real.log p.1 ≤ 0 := Real.log_nonpos hp1.le (hpr.le.trans hR1)
      rw [Real.log_pow, max_eq_right (by push_cast; linarith)]
      push_cast
      ring
    · have hmem : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hn]; exact hpr
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show p.1 ∉ Iio R from hpr)]
      simp
  have hGm : Measurable G := by
    simp only [hG]
    fun_prop
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := (Iio R).indicator G) (g := fun _ : ℝ => (1 : ℝ≥0∞))
      (hGm.indicator measurableSet_Iio).aemeasurable (by fun_prop)]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hsub : Iio R ∩ Ioi (0 : ℝ) ⊆ Ioc 0 R := fun x hx => ⟨hx.2, hx.1.le⟩
  have hint : IntegrableOn (fun s : ℝ => -2 * (s * Real.log s)) (Ioc 0 R) :=
    ((continuous_const.mul Real.continuous_mul_log).integrableOn_Icc (a := 0) (b := R)).mono_set
      Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun s : ℝ => -2 * (s * Real.log s) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have := Real.log_nonpos hs.1.le (hs.2.trans hR1)
    have := hs.1
    show (0:ℝ) ≤ -2 * (s * Real.log s)
    nlinarith
  have hrad : ∫⁻ s in Iio R ∩ Ioi (0 : ℝ), G s ≤
      ENNReal.ofReal (R ^ 2 / 2 - R ^ 2 * Real.log R) := by
    refine (lintegral_mono_set hsub).trans (le_of_eq ?_)
    rw [hG, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_neg_two_mul_mul_log hR0.le,
      intervalIntegral.integral_of_le hR0.le]
  have hang : ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) = ENNReal.ofReal (2 * π) := by
    rw [setLIntegral_const, one_mul, Real.volume_Ioo]
    congr 1
    ring
  rw [hang]
  calc (∫⁻ s in Iio R ∩ Ioi (0 : ℝ), G s) * ENNReal.ofReal (2 * π)
      ≤ ENNReal.ofReal (R ^ 2 / 2 - R ^ 2 * Real.log R) * ENNReal.ofReal (2 * π) := by
        gcongr
    _ = ENNReal.ofReal (Real.pi * R ^ 2 * (1 - 2 * Real.log R)) := by
        rw [← ENNReal.ofReal_mul' (by positivity)]
        congr 1
        ring
end GlobalTheory.LogDisc
