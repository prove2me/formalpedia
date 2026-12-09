-- Prove2me | solution 1 for HammingJohnsonCore.pow_ge_hamming_2r
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:29:38.234142+00:00
-- url     : https://prove2.me/submissions/64919d57-31b8-4c50-a663-1c55df5c2db9

import Theorems.hex_c2.hex_11.Thm_HammingJohnsonCore_pow_ge_hamming_2r_base

open HammingJohnsonCore

theorem solution (d q : Nat) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    2 * (d * (q - 1) + 1) ≤ q ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : 3 ≤ k
    · have hk := ih hk3
      have hpow : q ^ (k + 1) = q ^ k * q := Nat.pow_succ q k
      have h2 : 2 * q ^ k ≤ q ^ k * q := by
        rw [Nat.mul_comm 2 (q ^ k)]
        exact Nat.mul_le_mul_left (q ^ k) hq
      have hstep : (k + 1) * (q - 1) = k * (q - 1) + (q - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hbase : 2 * (q - 1) ≤ 2 * (k * (q - 1) + 1) := by
        have : 1 * (q - 1) ≤ k * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
        omega
      omega
    · have hk2 : k = 2 := by omega
      subst hk2
      exact pow_ge_hamming_2r_base q hq
