-- Prove2me | solution 1 for CartesianWedgeSNF.thm4_hypercube_pdet_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:23:17.332221+00:00
-- url     : https://prove2.me/submissions/794253fe-0fe1-458a-bb5a-5631e1184a05

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem solution (d : Nat) (hd : d ≥ 1) :
    (2 ^ d) ^ (d + 1) * (d * 2 ^ (d - 1)) = (2 ^ (2 * d)) * (d * 2 ^ (d * d - 1)) := by
  rw [← Nat.pow_mul]
  have hL : 2 ^ (d * (d + 1)) * (d * 2 ^ (d - 1)) = d * 2 ^ (d * (d + 1) + (d - 1)) := by
    rw [Nat.mul_comm d (2 ^ (d - 1)), ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]
  have hR : 2 ^ (2 * d) * (d * 2 ^ (d * d - 1)) = d * 2 ^ (2 * d + (d * d - 1)) := by
    rw [Nat.mul_comm d (2 ^ (d * d - 1)), ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]
  rw [hL, hR]
  congr 2
  have hsq : d * d ≥ 1 := Nat.mul_le_mul hd hd
  have hmul : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
  omega
