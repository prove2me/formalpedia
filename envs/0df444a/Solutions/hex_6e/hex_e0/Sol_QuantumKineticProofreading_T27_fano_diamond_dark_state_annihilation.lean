-- Prove2me | solution 1 for QuantumKineticProofreading.T27_fano_diamond_dark_state_annihilation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:42:46.160818+00:00
-- url     : https://prove2.me/submissions/653560f8-7f85-40b9-bf7e-ce2a6c8989b6

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (g0 w : Int) :
    fanoDiamondNum g0 g0 w = 0 := by
  unfold fanoDiamondNum
  have hsub : g0 - g0 = 0 := by omega
  rw [hsub, Int.mul_zero, Int.mul_zero, Int.zero_mul]
