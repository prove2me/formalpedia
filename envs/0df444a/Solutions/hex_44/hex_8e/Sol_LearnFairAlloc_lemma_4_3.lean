-- Prove2me | solution 3 for LearnFairAlloc.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T16:21:46.793972+00:00
-- url     : https://prove2.me/submissions/7ad5a837-2c33-4e41-a93d-b14597bfb26c

import Mathlib

theorem solution (s : ℕ) (hs : 2 ≤ s) (k : ℕ) (hk : k ≤ s) :
    ((s.choose k + s.choose (k + 1) : ℕ) : ℝ) / 2 ^ s ≤ 3 / 4 := by
  have hpair : ∀ (s k : ℕ), 2 ≤ s → k ≤ s →
      4 * ((s.choose k + s.choose (k + 1) : ℕ) : ℝ) ≤ 3 * (2:ℝ) ^ s := by
    intro s
    have H : ∀ s, 2 ≤ s → ∀ k, k ≤ s →
        4 * ((s.choose k + s.choose (k + 1) : ℕ) : ℝ) ≤ 3 * (2:ℝ) ^ s := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base =>
        intro k hk
        have hk2 : k ≤ 2 := by linarith
        have hkd : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hkd with rfl | rfl | rfl <;> norm_num
      | succ s hs ih =>
        intro k hk
        by_cases hks : k ≤ s
        · by_cases hk0 : k = 0
          · subst hk0
            have h0 := ih 0 (by linarith)
            simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right] at h0
            push_cast at h0
            simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right]
            push_cast
            have hp : (2:ℝ) ^ (s + 1) = 2 * (2:ℝ) ^ s := pow_succ' _ _
            rw [hp]
            nlinarith
          · have h1 := ih (k - 1) (by omega)
            have h2' := ih k hks
            rw [show k - 1 + 1 = k by omega] at h1
            push_cast at h1
            push_cast at h2'
            have e1 : (s + 1).choose k = s.choose (k - 1) + s.choose k := by
              have := Nat.choose_succ_succ s (k - 1)
              rw [show (k - 1).succ = k by omega] at this
              exact this
            have e2 : (s + 1).choose (k + 1) = s.choose k + s.choose (k + 1) :=
              Nat.choose_succ_succ _ _
            rw [e1, e2]
            push_cast
            have hp : (2:ℝ) ^ (s + 1) = 2 * (2:ℝ) ^ s := pow_succ' _ _
            rw [hp]
            nlinarith
        · have hke : k = s + 1 := by omega
          subst hke
          have hz : (s + 1).choose (s + 2) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          push_cast
          simp only [Nat.choose_self, hz, Nat.cast_one, Nat.cast_zero]
          nlinarith [show (4:ℝ) ≤ (2:ℝ) ^ (s + 1) by
            rw [show (4:ℝ) = (2:ℝ) ^ 2 by norm_num]
            gcongr <;> linarith]
    exact fun k hs hk => H s hs k hk
  have h := hpair s k hs hk
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ s)]
  linarith