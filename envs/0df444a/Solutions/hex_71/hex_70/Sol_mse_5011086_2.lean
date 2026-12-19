-- Prove2me | solution 2 for mse_5011086
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:38.751005+00:00
-- url     : https://prove2.me/submissions/25a30f4c-243c-43f0-b604-11ed6b159634

import Mathlib

/-!
# One-odd-update predecessors of 1

Source: https://math.stackexchange.com/questions/5011086
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks for formulas for odd Collatz trajectories with a prescribed
number of odd updates. We formalize the first predecessor case: for n > 1,
one update 3n + 1 followed by halvings reaches 1 exactly for the numbers
(4^j - 1)/3 with j > 1. Requiring n > 1 excludes the starting point 1 itself.
-/

private lemma power_four_form (j : ℕ) : ∃ m : ℕ, 4^j = 3*m + 1 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4*m + 1, ?_⟩
    rw [pow_succ, hm]
    ring

theorem solution : ∀ n : ℕ, 1 < n →
    ((∃ k : ℕ, 3*n + 1 = 2^k) ↔
    (∃ j : ℕ, 1 < j ∧ n = (4^j - 1) / 3)) := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    set j := k / 2
    have hpow : (2 : ℕ)^(2*j) = 4^j := by rw [pow_mul]; norm_num
    have hr : k = 2*j ∨ k = 2*j + 1 := by dsimp [j]; omega
    obtain ⟨m, hm⟩ := power_four_form j
    rcases hr with h | h
    · rw [h, hpow] at hk
      refine ⟨j, ?_, by omega⟩
      by_contra! hj
      interval_cases j <;> norm_num at hk <;> omega
    · rw [h, pow_succ, hpow, hm] at hk
      omega
  · rintro ⟨j, _, hj⟩
    obtain ⟨m, hm⟩ := power_four_form j
    refine ⟨2*j, ?_⟩
    rw [pow_mul]
    norm_num
    omega
