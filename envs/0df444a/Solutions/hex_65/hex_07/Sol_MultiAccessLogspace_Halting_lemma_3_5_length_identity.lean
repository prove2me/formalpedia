-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_5_length_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:27.856193+00:00
-- url     : https://prove2.me/submissions/4f70a30a-8d46-45f4-89f6-f4aa6cd9c3b2

import Mathlib

theorem solution (b d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    b - 1 + b * (b ^ (d - 1) - 1) = b ^ d - 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 1 ≤ b ^ e := Nat.one_le_pow _ _ hb
  rw [Nat.mul_sub, mul_one, pow_succ, mul_comm (b ^ e) b]
  have h2 : b ≤ b * b ^ e := Nat.le_mul_of_pos_right b h1
  omega
