-- Prove2me | solution 1 for LearnFairAlloc.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:33:03.462833+00:00
-- url     : https://prove2.me/submissions/e5c24f67-a6bc-4d2b-aaa7-8ed8a86288c1

import Mathlib

theorem P_choose_bound : ∀ s : ℕ, 2 ≤ s → ∀ j : ℕ, 4 * (s + 1).choose j ≤ 3 * 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro j
    rcases j with _ | _ | _ | _ | j <;> simp [Nat.choose]
  | succ s hs ih =>
    intro j
    rcases j with _ | j
    · simp; have := Nat.one_le_two_pow (n := s); omega
    · rw [Nat.choose_succ_succ', pow_succ]
      have h1 := ih j
      have h2 := ih (j + 1)
      nlinarith

theorem solution (s : ℕ) (hs : 2 ≤ s) (k : ℕ) (hk : k ≤ s) :
    ((s.choose k + s.choose (k + 1) : ℕ) : ℝ) / 2 ^ s ≤ 3 / 4 := by
  have h := P_choose_bound s hs (k + 1)
  rw [Nat.choose_succ_succ'] at h
  rw [div_le_iff₀ (by positivity)]
  have : ((4 * (s.choose k + s.choose (k + 1)) : ℕ) : ℝ) ≤ ((3 * 2 ^ s : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  push_cast; linarith
