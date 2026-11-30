-- Prove2me | solution 1 for IDPDilation.corollary_13_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:46.821164+00:00
-- url     : https://prove2.me/submissions/634cb358-2acc-4679-90e9-6f09abb06298

import Mathlib

theorem solution (c K : ℕ) (hK : 2 ≤ K) (f : ℕ → ℕ) (h0 : f 0 = 1)
    (hstep : ∀ d, f (d + 1) ≤ 2 ^ (c * K ^ 2 ^ d) * f d) :
    ∀ d, f d ≤ 2 ^ (c * K ^ 2 ^ d) := by
  intro d
  induction d with
  | zero => rw [h0]; exact Nat.one_le_two_pow
  | succ d ih =>
    have hX : 2 ≤ K ^ 2 ^ d := le_trans hK (Nat.le_self_pow (by positivity) K)
    have hsq : 2 * K ^ 2 ^ d ≤ K ^ 2 ^ (d + 1) := by
      rw [pow_succ, pow_mul]
      rw [sq]
      exact Nat.mul_le_mul_right _ hX
    calc f (d + 1) ≤ 2 ^ (c * K ^ 2 ^ d) * f d := hstep d
      _ ≤ 2 ^ (c * K ^ 2 ^ d) * 2 ^ (c * K ^ 2 ^ d) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (c * (2 * K ^ 2 ^ d)) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (c * K ^ 2 ^ (d + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hsq)
