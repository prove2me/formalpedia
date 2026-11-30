-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.singularMeasureRightIntervalSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:30:24.761984+00:00
-- url     : https://prove2.me/submissions/9e397c93-dbaa-43e5-b65f-561825add739

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
set_option autoImplicit false

/-- A finite singular measure has vanishing right-interval density
at Lebesgue-almost every real point. -/
theorem solution (mu : Measure Real) [IsFiniteMeasure mu]
    (hs : mu ⟂ₘ (volume : Measure Real)) :
    ∀ᵐ x ∂(volume : Measure Real),
      Tendsto (fun h : Real => (mu (Ioc x (x+h))).toReal / h)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv mu (volume : Measure Real),
    hs.rnDeriv_ae_eq_zero] with x hx hz
  rw [show mu.rnDeriv volume x = 0 from hz] at hx
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  have hBall : Tendsto (fun h : Real => (mu (closedBall x h)).toReal / (2*h))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    simp [Function.comp_def,Real.volume_closedBall,ENNReal.toReal_div,
      ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*h)]
  have hUpper : Tendsto (fun h : Real => 2*((mu (closedBall x h)).toReal / (2*h)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using tendsto_const_nhds.mul hBall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hh)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    have hsub : Ioc x (x+h) ⊆ closedBall x h := by
      rw [Real.closedBall_eq_Icc]
      intro y hy
      exact ⟨by linarith [hy.1],hy.2⟩
    have hle := ENNReal.toReal_mono (measure_ne_top mu _) (measure_mono hsub)
    calc
      _ ≤ (mu (closedBall x h)).toReal / h := div_le_div_of_nonneg_right hle hp.le
      _ = _ := by field_simp
