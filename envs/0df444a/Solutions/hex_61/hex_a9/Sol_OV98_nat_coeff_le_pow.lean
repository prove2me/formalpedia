-- Prove2me | solution 1 for OV98.nat_coeff_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:55:55.743273+00:00
-- url     : https://prove2.me/submissions/52de6908-70cd-4e8c-bbb5-b7cb650951b4

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (k c p : Nat) (hk : c ≤ k) :
    c * k ^ p ≤ k ^ (p + 1) := by
  have hpow : k ^ (p + 1) = k * k ^ p := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact Nat.mul_le_mul_right (k ^ p) hk
