-- Prove2me | solution 1 for QuantumCRNT.T21_L3_routh_hurwitz_c1_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:39:03.599248+00:00
-- url     : https://prove2.me/submissions/a337afe7-8d8b-4db5-9086-92b906d64215

import Theorems.hex_ff.hex_43.Thm_QuantumCRNT_T20_L3_routh_hurwitz_c0_positive
import Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int

open QuantumCRNT

theorem solution (p q : Int) (hq : 0 < q) (h : 31 * q ≤ 100 * p) :
    0 < 3 * p * p + 4 * p * q - q * q := by
  have hc0 := T20_L3_routh_hurwitz_c0_positive p q hq h
  have hp : 0 < p := by omega
  have hpp : 0 < p * p := mul_pos_int hp hp
  have hpq : 0 < p * q := mul_pos_int hp hq
  have a1 : 3 * p * p = 3 * (p * p) := by ac_rfl
  have a2 : 3 * p * q = 3 * (p * q) := by ac_rfl
  have a3 : 4 * p * q = 4 * (p * q) := by ac_rfl
  rw [a2] at hc0
  rw [a1, a3]
  omega
