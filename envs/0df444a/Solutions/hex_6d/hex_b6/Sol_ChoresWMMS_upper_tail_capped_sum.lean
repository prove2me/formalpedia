-- Prove2me | solution 1 for ChoresWMMS.upper_tail_capped_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:17:47.720577+00:00
-- url     : https://prove2.me/submissions/2c83a7f8-3186-4481-9a30-ab0254cd7aa9

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset

theorem solution {M : Type} [Fintype M] (p : M → ℝ) (b c : ℝ) (hbc : b ≤ c) :
    ∑ h ∈ univ.filter (fun h => b < p h), min (p h) c
      = ∑ h, max (p h - b) 0 - ∑ h, max (p h - c) 0
        + b * ((univ.filter (fun h => b < p h)).card : ℝ) := by
  rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases h1 : b < p h
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : p h ≤ c
    · rw [min_eq_left h2, max_eq_left (by linarith), max_eq_right (by linarith)]
      push_cast; ring
    · push Not at h2
      rw [min_eq_right h2.le, max_eq_left (by linarith), max_eq_left (by linarith)]
      push_cast; ring
  · rw [if_neg h1, if_neg h1]
    push Not at h1
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    push_cast; ring
