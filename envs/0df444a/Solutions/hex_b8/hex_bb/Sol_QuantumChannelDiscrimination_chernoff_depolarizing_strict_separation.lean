-- Prove2me | solution 1 for QuantumChannelDiscrimination.chernoff_depolarizing_strict_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:11:54.60033+00:00
-- url     : https://prove2.me/submissions/b1d35484-fadb-4aef-a7d9-fac91e129f08

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d p D : Int) (hd : 2 ≤ d) (hp : 0 < p) :
    (D - p) * (d * d) + p < (D - p) * (d * d) + p * d := by
  have h1 : p * d - p = p * (d - 1) := by rw [Int.mul_sub, Int.mul_one]
  have hpos : 0 < p * (d - 1) := Int.mul_pos hp (by omega)
  omega
