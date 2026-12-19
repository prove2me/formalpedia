-- Prove2me | solution 1 for ChoresWMMS.dyadic_budget_remainder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:42:11.736035+00:00
-- url     : https://prove2.me/submissions/f272bc8d-98fd-4c95-a264-9fe5dba09fb5

import Mathlib

open Finset

theorem solution (w : ℝ) (hw : 0 < w) (p : ℕ → ℕ) (hp : Monotone p) (n : ℕ)
    (hrun : ∀ k < n, ∑ j ∈ range k, w / 2 ^ (p j) < 3 * w) :
    ∑ j ∈ range n, w / 2 ^ (p j) ≤ 3 * w := by
  have hscale : ∀ a b : ℕ, a ≤ b → w / 2 ^ a = 2 ^ (b - a) * (w / 2 ^ b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp
  -- invariant: the remaining budget is a natural multiple of the last cost
  have inv : ∀ k, 1 ≤ k → k ≤ n → ∃ m : ℕ,
      3 * w - ∑ j ∈ range k, w / 2 ^ (p j) = m * (w / 2 ^ (p (k - 1))) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkn
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · refine ⟨3 * 2 ^ (p 0) - 1, ?_⟩
        have h1 : 1 ≤ 3 * 2 ^ (p 0) := by have := Nat.one_le_two_pow (n := p 0); omega
        rw [Nat.cast_sub h1]
        push_cast
        simp only [range_one, sum_singleton]
        field_simp
      · obtain ⟨m, hm⟩ := ih hkpos (by omega)
        have hlt := hrun k (by omega)
        have hc : 0 < w / 2 ^ (p (k - 1)) := by positivity
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · rw [h0] at hm; simp at hm; linarith
          · exact h0
        have hd := hscale (p (k - 1)) (p k) (hp (Nat.sub_le k 1))
        have h2 : 1 ≤ m * 2 ^ (p k - p (k - 1)) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
        refine ⟨m * 2 ^ (p k - p (k - 1)) - 1, ?_⟩
        rw [Nat.cast_sub h2, sum_range_succ, Nat.add_sub_cancel]
        push_cast
        have : 3 * w - (∑ j ∈ range k, w / 2 ^ p j + w / 2 ^ p k) =
            (3 * w - ∑ j ∈ range k, w / 2 ^ p j) - w / 2 ^ p k := by ring
        rw [this, hm, hd]
        ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  · obtain ⟨m, hm⟩ := inv n hn le_rfl
    have : 0 ≤ (m : ℝ) * (w / 2 ^ (p (n - 1))) := by positivity
    linarith
