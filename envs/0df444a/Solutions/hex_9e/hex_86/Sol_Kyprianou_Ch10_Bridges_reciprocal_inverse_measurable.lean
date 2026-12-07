-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reciprocal_inverse_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:18:09.712484+00:00
-- url     : https://prove2.me/submissions/cf989a4f-553a-4596-9339-1807b0081bd7

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (u : Mass) :
    Measurable (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by
  let σ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  have hF := (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.1
  have ht (r : Time) : MeasurableSet {w | σ w < (r : Mass)} :=
    hF r _ (reciprocal_inverse_before_natural_past X hX u r)
  apply measurable_of_Iio
  intro b
  change MeasurableSet {w | σ w < b}
  by_cases hb : b = ⊤
  · rw [hb]
    have he : {w | σ w < ⊤} = ⋃ n : ℕ, {w | σ w < ((n : Time) : Mass)} := by
      ext w
      constructor
      · intro hw
        obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt (show σ w < ⊤ from hw))
        exact mem_iUnion.mpr ⟨n,show σ w < ((n : Time) : Mass) by simpa using hn⟩
      · intro hw
        obtain ⟨n, hn⟩ := mem_iUnion.mp hw
        exact (show σ w < ((n : Time) : Mass) from hn).trans ENNReal.coe_lt_top
    rw [he]
    exact MeasurableSet.iUnion (fun n => ht (n : Time))
  · have h := ht b.toNNReal
    rwa [ENNReal.coe_toNNReal hb] at h
