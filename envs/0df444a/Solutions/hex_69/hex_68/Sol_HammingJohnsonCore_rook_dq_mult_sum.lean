-- Prove2me | solution 1 for HammingJohnsonCore.rook_dq_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:30:11.463533+00:00
-- url     : https://prove2.me/submissions/bfebe2e0-7eef-492d-be7c-93ce133007c3

theorem solution (q : Nat) (hq : 4 ≤ q) :
    (2 * q - 2) + (q * q - 4 * q + 4) + 1 + (2 * q - 4) + 1 = q * q := by
  have h : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq
  omega
