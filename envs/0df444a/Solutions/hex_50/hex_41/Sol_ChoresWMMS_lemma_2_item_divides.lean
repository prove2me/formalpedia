-- Prove2me | solution 1 for ChoresWMMS.lemma_2_item_divides
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:35:33.706961+00:00
-- url     : https://prove2.me/submissions/a1c53608-88c1-437f-9465-da2c248f276e

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

open ChoresWMMS

theorem solution (k : ℕ) (hk : 2 ≤ k) (i j : ℕ) (hj : 1 ≤ j) (hji : j < i) :
    ∃ c : ℕ, 1 ≤ c ∧ T4.weight k j = (c : ℝ) * (2 * T4.weight k i) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
  have hi1 : j + d + 1 ≠ 1 := by omega
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain rfl : j = 1 := by omega
    refine ⟨2 ^ ((k' + 1) * (d + 1)), Nat.one_le_two_pow, ?_⟩
    simp only [T4.weight, if_neg hi1]
    push_cast
    rw [← pow_mul]
    rw [show 1 + d - 1 = d by omega]
    field_simp
    simp only [← pow_succ, ← pow_add]
    congr 1
    ring
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    have hj1 : j' + 2 ≠ 1 := by omega
    refine ⟨2 ^ (k' * d + k' + d), Nat.one_le_two_pow, ?_⟩
    simp only [T4.weight, if_neg hj1, if_neg hi1]
    push_cast
    rw [← pow_mul, ← pow_mul]
    rw [show j' + 2 + d - 1 = j' + d + 1 by omega]
    field_simp
    simp only [← pow_succ, ← pow_add]
    congr 1
    ring
