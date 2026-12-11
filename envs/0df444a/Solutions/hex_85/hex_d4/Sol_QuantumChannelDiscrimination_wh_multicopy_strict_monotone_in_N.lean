-- Prove2me | solution 1 for QuantumChannelDiscrimination.wh_multicopy_strict_monotone_in_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:09:12.235595+00:00
-- url     : https://prove2.me/submissions/bdc559ff-6869-4d11-b3a4-3cd817f27829

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d N : Nat) (hd : 2 ≤ d) :
    (d - 1) ^ (N + 1) * (d + 1) ^ N < (d - 1) ^ N * (d + 1) ^ (N + 1) := by
  have h1 : (d - 1) ^ (N + 1) * (d + 1) ^ N = ((d - 1) ^ N * (d + 1) ^ N) * (d - 1) := by
    rw [Nat.pow_succ]; ac_rfl
  have h2 : (d - 1) ^ N * (d + 1) ^ (N + 1) = ((d - 1) ^ N * (d + 1) ^ N) * (d + 1) := by
    rw [Nat.pow_succ]; ac_rfl
  rw [h1, h2]
  have hpos1 : 0 < (d - 1) ^ N := Nat.pow_pos (by omega)
  have hpos2 : 0 < (d + 1) ^ N := Nat.pow_pos (by omega)
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hpos1 hpos2)
