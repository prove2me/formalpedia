-- Prove2me | solution 1 for Romaniv2026ClearRings.continuous_interval_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:25:37.174418+00:00
-- url     : https://prove2.me/submissions/3e0c901f-8476-4dd5-ba00-34756aac3f14

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

open Romaniv2026ClearRings
open Matrix

theorem solution :
    IsTwoGoodRing C(unitInterval, ℝ) ∧ IsClearRing C(unitInterval, ℝ) ∧
      ¬ RightURSROne C(unitInterval, ℝ) := by
  have h2 : IsTwoGoodRing C(unitInterval, ℝ) := by
    intro f
    refine ⟨⟨fun t => f t / 2 + |f t| + 1, by fun_prop⟩,
      ⟨fun t => f t / 2 - |f t| - 1, by fun_prop⟩, ?_, ?_, ?_⟩
    · rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro t
      have h1 := abs_nonneg (f t)
      have h2 := neg_abs_le (f t)
      simp only [ContinuousMap.coe_mk]
      intro h
      linarith
    · rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro t
      have h1 := abs_nonneg (f t)
      have h2 := le_abs_self (f t)
      simp only [ContinuousMap.coe_mk]
      intro h
      linarith
    · ext t
      simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk]
      ring
  refine ⟨h2, ?_, ?_⟩
  · intro f
    obtain ⟨u, v, hu, hv, rfl⟩ := h2 f
    refine ⟨u, v, ?_, hv, rfl⟩
    obtain ⟨uu, rfl⟩ := hu
    exact ⟨↑uu⁻¹, uu⁻¹.isUnit, by rw [uu.mul_inv, one_mul]⟩
  · intro h
    obtain ⟨a, ha⟩ : ∃ a : C(unitInterval, ℝ), ∀ t, a t = 2 * (t : ℝ) - 1 :=
      ⟨⟨fun t => 2 * (t : ℝ) - 1, by fun_prop⟩, fun t => rfl⟩
    obtain ⟨r, -, hr⟩ := h a (1 - a * a) a 1 (by ring)
    rw [ContinuousMap.isUnit_iff_forall_ne_zero] at hr
    have hcont : Continuous (fun t : unitInterval => (a + (1 - a * a) * r) t) :=
      (a + (1 - a * a) * r).continuous
    have h0 : (a + (1 - a * a) * r) 0 = -1 := by
      simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        ContinuousMap.one_apply, ha]
      norm_num
    have h1 : (a + (1 - a * a) * r) 1 = 1 := by
      simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        ContinuousMap.one_apply, ha]
      norm_num
    have hivt := intermediate_value_univ (0 : unitInterval) 1 hcont
    have hmem : (0 : ℝ) ∈ Set.Icc ((a + (1 - a * a) * r) 0) ((a + (1 - a * a) * r) 1) := by
      rw [h0, h1]
      constructor <;> norm_num
    obtain ⟨t, ht⟩ := hivt hmem
    exact hr t ht
