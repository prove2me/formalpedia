-- Prove2me | solution 1 for ChoresWMMS.slot_charging_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:03:04.853548+00:00
-- url     : https://prove2.me/submissions/88b89eed-6ccd-45df-ba1e-8e243081e043

import Mathlib

open Finset

theorem solution (q : ℕ) (c F : ℕ → ℝ) (b L : ℝ) (hF : ∀ k, 0 ≤ F k)
    (hfirst : 0 < q → c 0 ≤ b) (hcharge : ∀ k, k + 1 < q → c (k + 1) ≤ F k)
    (hL : ∑ k ∈ range q, F k ≤ L) (hb : 0 ≤ b) :
    ∑ k ∈ range q, c k ≤ L + b := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at hL ⊢; linarith
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [sum_range_succ']
    have h1 : ∑ k ∈ range p, c (k + 1) ≤ ∑ k ∈ range p, F k :=
      sum_le_sum (fun k hk => hcharge k (by simp at hk; omega))
    have h2 : ∑ k ∈ range p, F k ≤ ∑ k ∈ range (p + 1), F k := by
      rw [sum_range_succ]; linarith [hF p]
    have h3 := hfirst hq
    linarith
