-- Prove2me | solution 1 for Yao2026CycleCounts.summable_pow_div_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:23:45.520185+00:00
-- url     : https://prove2.me/submissions/d180d895-fea5-40aa-8465-5725a88f5997

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib
open Yao2026CycleCounts

open Finset Filter Topology

theorem solution {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun k : ℕ => μ ^ k / (2 * k)) ↔ μ < 1 := by
  constructor
  · intro hs
    by_contra hcon
    push Not at hcon
    have hh : Summable (fun k : ℕ => 1 / (2 * (k:ℝ))) := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk' : (0:ℝ) < 2 * k := by positivity
        rw [div_le_div_iff_of_pos_right hk']
        exact one_le_pow₀ hcon
    have : Summable (fun k : ℕ => 1 / (k:ℝ)) := by
      have := hh.mul_left 2
      refine this.congr (fun k => ?_)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (k:ℝ) ≠ 0 := by positivity
        field_simp
    exact Real.not_summable_one_div_natCast this
  · intro h
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_geometric_of_lt_one hμ.le h)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 : (1:ℝ) ≤ 2 * k := by
        have : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact div_le_self (by positivity) hk1


