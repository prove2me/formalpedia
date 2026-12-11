-- Prove2me | solution 1 for QuantumCRNT.T22_L3_routh_hurwitz_H2_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:39:20.296494+00:00
-- url     : https://prove2.me/submissions/3cee76d9-2117-4b2f-8eb2-528797f9757a

import Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int

open QuantumCRNT

theorem solution (p q : Int) (hq : 0 < q) (h : 31 * q ≤ 100 * p) :
    0 < 4 * (p * p * p) + 11 * (p * p * q) + 12 * (p * q * q) - 3 * (q * q * q) := by
  have hp : 0 < p := by omega
  have hq2 : 0 < q * q := mul_pos_int hq hq
  have hq3 : 0 < q * q * q := mul_pos_int hq2 hq
  have hp3 : 0 < p * p * p := mul_pos_int (mul_pos_int hp hp) hp
  have hp2q : 0 < p * p * q := mul_pos_int (mul_pos_int hp hp) hq
  have h12 : 372 * (q * q * q) ≤ 100 * (12 * (p * q * q)) := by
    have hm := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ q * q)
    have a1 : 31 * q * (q * q) = 31 * (q * q * q) := by ac_rfl
    have a2 : 100 * p * (q * q) = 100 * (p * q * q) := by ac_rfl
    rw [a1, a2] at hm
    omega
  omega
