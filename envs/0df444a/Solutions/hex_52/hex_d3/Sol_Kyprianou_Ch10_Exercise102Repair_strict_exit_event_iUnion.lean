-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.strict_exit_event_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:14:52.495639+00:00
-- url     : https://prove2.me/submissions/1a73c0c3-f150-4f6d-a1ab-9a5281fc7eb7

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)

private theorem strict_upper_clock_mono {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (w : Ω) : Monotone (fun a : ℝ => firstAbove X a w) := by
  intro a b hab
  apply sInf_le_sInf
  rintro s ⟨hs, hp, h⟩
  exact ⟨hs, hp, hab.trans_lt h⟩

private theorem strict_upper_clock_eventually_above {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (w : Ω) (t : Time) (a : ℝ)
    (hb : BddAbove ((fun s : Time => X.path s w) '' Icc (0 : Time) (t + 1))) :
    ∃ N : ℕ, ∀ n ≥ N, (t : Mass) < firstAbove X (a + (n : ℝ)) w := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨N, hN⟩ := exists_nat_gt (C - a)
  refine ⟨N, ?_⟩
  intro n hn
  have hCN : C < a + (n : ℝ) := by
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hSep : ((t + 1 : Time) : Mass) ≤ firstAbove X (a + (n : ℝ)) w := by
    unfold firstAbove
    apply le_sInf
    rintro s ⟨hs, _, hc⟩
    by_contra! hlt
    have hsto : s.toNNReal ≤ t + 1 := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hs]
      exact hlt.le
    exact (hc.trans_le (hC ⟨s.toNNReal, ⟨zero_le, hsto⟩, rfl⟩)).not_gt hCN
  exact (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ zero_lt_one)).trans_le hSep

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (a : ℝ) (t : Time) (B : Set ℝ)
    (hb : ∀ w, BddAbove ((fun s : Time => X.path s w) '' Icc (0 : Time) (t + 1))) :
    (⋃ n : ℕ, {w | (t : Mass) <
        min (Levy.firstStrictNegative X.path w) (firstAbove X (a + (n : ℝ)) w) ∧ X.path t w ∈ B}) =
      {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧ X.path t w ∈ B} := by
  ext w
  simp only [mem_iUnion, mem_setOf_eq, lt_min_iff]
  constructor
  · rintro ⟨n, ⟨hn, _⟩, hB⟩
    exact ⟨hn, hB⟩
  · rintro ⟨hn, hB⟩
    obtain ⟨N, hN⟩ := strict_upper_clock_eventually_above X w t a (hb w)
    exact ⟨N, ⟨hn, hN N le_rfl⟩, hB⟩
