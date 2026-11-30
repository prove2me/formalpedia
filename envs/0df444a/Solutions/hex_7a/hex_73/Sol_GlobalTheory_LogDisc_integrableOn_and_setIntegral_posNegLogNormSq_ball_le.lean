-- Prove2me | solution 1 for GlobalTheory.LogDisc.integrableOn_and_setIntegral_posNegLogNormSq_ball_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:18:49.110089+00:00
-- url     : https://prove2.me/submissions/ea037289-8d1c-4fc6-8278-7e07f542d83a

import Mathlib
import Definitions.hex_96.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularityBallIntegralBound
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_LogDisc_lintegral_ball_zero_le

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
theorem _root_.solution :
    ∀ (b : ℂ) (R : ℝ), 0 < R → R ≤ 1 →
      MeasureTheory.IntegrableOn (fun x : ℂ => max 0 (-Real.log (‖x‖ ^ 2))) (Metric.ball b R) ∧
      ∫ x in Metric.ball b R, max 0 (-Real.log (‖x‖ ^ 2)) ≤
        Real.pi * R ^ 2 * (1 - 2 * Real.log (R ^ 2)) := by
  intro b R hR0 hR1
  set f : ℂ → ℝ := fun x => max 0 (-Real.log (‖x‖ ^ 2)) with hf
  have hfm : Measurable f := by
    simp only [hf]
    fun_prop
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  set c : ℝ := -Real.log (R ^ 2) with hc
  have hlogR : Real.log R ≤ 0 := Real.log_nonpos hR0.le hR1
  have hlogR2 : Real.log (R ^ 2) = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
  have hc0 : 0 ≤ c := by rw [hc, hlogR2]; linarith
  have hpt : ∀ x, ENNReal.ofReal (f x) ≤
      (Metric.ball (0:ℂ) R).indicator (fun x => ENNReal.ofReal (f x)) x + ENNReal.ofReal c := by
    intro x
    by_cases hx : x ∈ Metric.ball (0:ℂ) R
    · rw [indicator_of_mem hx]; exact le_self_add
    · rw [indicator_of_notMem hx, zero_add]
      apply ENNReal.ofReal_le_ofReal
      have hRx : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
      apply max_le hc0
      rw [hc, neg_le_neg_iff]
      exact Real.log_le_log (by positivity) (by nlinarith [norm_nonneg x])
  have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have hbound : ∫⁻ x in Metric.ball b R, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (Real.pi * R ^ 2 * (1 - 2 * Real.log (R ^ 2))) := by
    calc ∫⁻ x in Metric.ball b R, ENNReal.ofReal (f x)
        ≤ ∫⁻ x in Metric.ball b R, ((Metric.ball (0:ℂ) R).indicator
            (fun x => ENNReal.ofReal (f x)) x + ENNReal.ofReal c) := lintegral_mono hpt
      _ = (∫⁻ x in Metric.ball b R, (Metric.ball (0:ℂ) R).indicator
            (fun x => ENNReal.ofReal (f x)) x) + ENNReal.ofReal c * volume (Metric.ball b R) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ (∫⁻ x, (Metric.ball (0:ℂ) R).indicator (fun x => ENNReal.ofReal (f x)) x) +
            ENNReal.ofReal c * volume (Metric.ball b R) := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (Real.pi * R ^ 2 * (1 - 2 * Real.log R)) +
            ENNReal.ofReal (c * (Real.pi * R ^ 2)) := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet, Complex.volume_ball]
          gcongr
          · exact lintegral_ball_zero_le hR0 hR1
          · apply le_of_eq
            rw [hpi, ← ENNReal.ofReal_pow hR0.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hc0]
            congr 1
            ring
      _ = ENNReal.ofReal (Real.pi * R ^ 2 * (1 - 2 * Real.log (R ^ 2))) := by
          have hpi0 := Real.pi_pos
          have h12 : 0 ≤ 1 - 2 * Real.log R := by linarith
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hc, hlogR2]
          ring
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball b R)] f :=
    Filter.Eventually.of_forall hf0
  have hint : IntegrableOn f (Metric.ball b R) :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hfm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal ?_ hbound
  have := Real.pi_pos
  have : 0 ≤ 1 - 2 * Real.log (R ^ 2) := by rw [hlogR2]; linarith
  positivity
end GlobalTheory.LogDisc
