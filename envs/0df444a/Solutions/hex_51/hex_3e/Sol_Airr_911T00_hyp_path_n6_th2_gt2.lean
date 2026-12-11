-- Prove2me | solution 1 for Airr_911T00.hyp_path_n6_th2_gt2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:49:28.300365+00:00
-- url     : https://prove2.me/submissions/d1a86d4a-38e9-489f-a2cc-3b93de64a2e3

import Mathlib.Tactic
theorem solution (d : Nat) (hd : 4 ≤ d) :
    2 * (d * d * d - 7 * d - 7) < 2 ^ (d + 1) * (d * d - 2 * d - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  have hx : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have e1 : (k+4)*(k+4)*(k+4) - 7*(k+4) - 7 = k*k*k+12*k*k+41*k+29 := by apply Nat.sub_eq_of_eq_add; ring_nf; omega
  have e2 : (k+4)*(k+4) - 2*(k+4) - 6 = k*k+6*k+2 := by apply Nat.sub_eq_of_eq_add; ring_nf; omega
  rw [e1, e2]
  simp only [pow_add]
  generalize 2 ^ k = x at hx
  norm_num
  nlinarith [Nat.mul_le_mul hx hx, Nat.zero_le k, Nat.zero_le (k*k), Nat.zero_le (k*k*k), Nat.mul_le_mul_right (k*k) hx, Nat.mul_le_mul_right k hx]
