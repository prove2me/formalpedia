-- Prove2me | solution 1 for integral_ball_log_sq_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:42.182135+00:00
-- url     : https://prove2.me/submissions/ce8fa0f1-018d-4f41-9014-758158acb4d1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, t ≤ 1 ∧ ∫ y in ball (0 : ℂ) t, Real.log ‖y‖ ^ 2 ≤ ε := by
  have hi : Integrable ((ball (0 : ℂ) 1).indicator fun y : ℂ => Real.log ‖y‖ ^ 2) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_ball_log_norm_sq 1)
  have hs : Tendsto (fun t : ℝ => volume (ball (0 : ℂ) t)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Complex.volume_ball]
    have : Tendsto (fun t : ℝ => ENNReal.ofReal t ^ 2 * (NNReal.pi : ENNReal)) (𝓝 0)
        (𝓝 (ENNReal.ofReal 0 ^ 2 * NNReal.pi)) := by
      refine ENNReal.Tendsto.mul_const
        (((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.continuous_ofReal.tendsto 0)) ?_
      right; exact ENNReal.coe_ne_top
    simp only [ENNReal.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := hi.tendsto_setIntegral_nhds_zero hs
  have hev := (h.eventually (Iio_mem_nhds hε)).and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨t, ht, ht0, ht1⟩ := hev.exists
  refine ⟨t, ht0, ht1, ?_⟩
  have e : ∫ y in ball (0 : ℂ) t, (ball (0 : ℂ) 1).indicator (fun y : ℂ => Real.log ‖y‖ ^ 2) y =
      ∫ y in ball (0 : ℂ) t, Real.log ‖y‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun y hy =>
      indicator_of_mem (ball_subset_ball ht1 hy) _
  rw [← e]; exact ht.le
