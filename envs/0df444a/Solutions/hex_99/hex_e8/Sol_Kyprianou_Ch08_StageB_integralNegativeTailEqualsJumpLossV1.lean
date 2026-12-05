-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.integralNegativeTailEqualsJumpLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:40:24.788246+00:00
-- url     : https://prove2.me/submissions/49b66504-059c-4f94-a278-21d393974c0a

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [SFinite ν] :
    (∫⁻ y in Ici (0 : ℝ), ν {z : ℝ | y + z < 0} ∂volume) =
      ∫⁻ z : ℝ, ENNReal.ofReal (-z) ∂ν := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ici 0)
  let B : Set (ℝ × ℝ) := {p | p.1 + p.2 < 0}
  let f : ℝ × ℝ → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hB : MeasurableSet B := measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  have hf : Measurable f := measurable_const.indicator hB
  have hright (y : ℝ) : (∫⁻ z, f (y,z) ∂ν) = ν {z : ℝ | y + z < 0} := by
    change (∫⁻ z, ({z : ℝ | y + z < 0} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν) = _
    have hs : MeasurableSet {z : ℝ | y + z < 0} :=
      measurableSet_lt (measurable_const.add measurable_id) measurable_const
    rw [lintegral_indicator hs, lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hleft (z : ℝ) : (∫⁻ y, f (y,z) ∂μ) = ENNReal.ofReal (-z) := by
    have hset : {y : ℝ | y + z < 0} = Iio (-z) := by
      ext y
      change y + z < 0 ↔ y < -z
      constructor <;> intro hy <;> linarith
    change (∫⁻ y, ({y : ℝ | y + z < 0} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ) = _
    rw [hset, lintegral_indicator measurableSet_Iio, lintegral_const, one_mul, Measure.restrict_apply_univ,
      show μ (Iio (-z)) = volume (Iio (-z) ∩ Ici 0) from Measure.restrict_apply measurableSet_Iio]
    rw [inter_comm, Ici_inter_Iio, Real.volume_Ico, sub_zero]
  simp_rw [← hright, ← hleft]
  exact lintegral_lintegral_swap hf.aemeasurable
