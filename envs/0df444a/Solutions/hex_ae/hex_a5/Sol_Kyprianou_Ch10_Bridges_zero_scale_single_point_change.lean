-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.zero_scale_single_point_change
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:15:19.957332+00:00
-- url     : https://prove2.me/submissions/381357dd-db54-410c-918d-bf8be466210c

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem solution (T : Mechanism.Parameters) (W : Time → ℝ) (hW : IsZeroScaleFunction T W)
    (a : Time) (c : ℝ) (hc : 0 ≤ c) :
    IsZeroScaleFunction T (fun y => if y = a then c else W y) := by
  refine ⟨fun y => ?_, fun θ hθ => ?_⟩
  · change 0 ≤ (if y = a then c else W y)
    split_ifs <;> first | exact hc | exact hW.1 y
  · refine (lintegral_congr_ae ?_).trans (hW.2 θ hθ)
    have hcf : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ (a : ℝ) := by
      exact ae_iff.mpr (by simp)
    filter_upwards [ae_mono Measure.restrict_le_self hcf,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
        measurableSet_Ioi] with y hy hypos
    have hne : y.toNNReal ≠ a := by
      intro he
      apply hy
      rw [← Real.coe_toNNReal _ hypos.le, he]
    simp [hne]
