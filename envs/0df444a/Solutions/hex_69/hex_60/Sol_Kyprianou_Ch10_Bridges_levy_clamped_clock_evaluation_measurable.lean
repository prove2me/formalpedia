-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_clamped_clock_evaluation_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:15:29.421485+00:00
-- url     : https://prove2.me/submissions/8010201c-812e-4d6c-8e87-c2c838cf1678

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_c2.hex_54.Thm_Kyprianou_Ch10_Bridges_clamped_clock_measurable_in_history
import Theorems.hex_ff.hex_6d.Thm_Kyprianou_Ch10_Bridges_levy_clamped_path_jointly_measurable_in_history
import Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (u : Mass) (r : Time) :
    @Measurable Ω ℝ (levyNaturalPast X r) inferInstance (fun w =>
      X.path (min (Clock.inverse (Clock.reciprocal X.path w) u) (r : Mass)).toNNReal w) := by
  let σ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let s := fun w => (min (σ w) (r : Mass)).toNNReal
  have hs : @Measurable Ω Time (levyNaturalPast X r) inferInstance s :=
    ENNReal.measurable_toNNReal.comp
      (clamped_clock_measurable_in_history (levyNaturalPast X)
        (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).1
        σ (reciprocal_inverse_before_natural_past X hX u) r)
  have hJ := levy_clamped_path_jointly_measurable_in_history X hX r
  have he (w : Ω) : min (s w) r = s w := by
    apply min_eq_left
    simpa only [ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right (σ w) (r : Mass))
  have hEq : (fun w => X.path (min (s w) r) w) = fun w => X.path (s w) w := by
    funext w
    rw [he]
  rw [← show (fun w => X.path (s w) w) = _ from rfl, ← hEq]
  exact hJ.comp (hs.prodMk measurable_id)
