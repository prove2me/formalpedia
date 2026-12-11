-- Prove2me | solution 1 for QuantumChannelDiscrimination.odd_subset_power_gap_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:09:00.910074+00:00
-- url     : https://prove2.me/submissions/9fafd9c3-b3f8-4ecd-aadb-2fcfff6962f6

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Nat) (hd : 2 ≤ d) : ∀ (N : Nat),
    (d - 1) ^ (N + 1) < (d + 1) ^ (N + 1)
  | 0 => by simp; omega
  | N + 1 => by
    have ih := solution d hd N
    have h1 : (d - 1) ^ (N + 2) = (d - 1) ^ (N + 1) * (d - 1) := rfl
    have h2 : (d + 1) ^ (N + 2) = (d + 1) ^ (N + 1) * (d + 1) := rfl
    rw [h1, h2]
    have hle : (d - 1) ^ (N + 1) * (d - 1) ≤ (d - 1) ^ (N + 1) * (d + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hlt : (d - 1) ^ (N + 1) * (d + 1) < (d + 1) ^ (N + 1) * (d + 1) :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    omega
