-- Prove2me | solution 1 for QuantumChannelDiscrimination.depolarizing_vs_symplectic_bent_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:10:58.615226+00:00
-- url     : https://prove2.me/submissions/05e95b3e-f63e-4ec9-8056-548432914a07

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Int) :
    d * (d + 1) - 2 * (d + 1) = (d + 1) * (d - 2) := by
  rw [Int.mul_sub, Int.mul_comm d (d + 1), Int.mul_comm 2 (d + 1)]
