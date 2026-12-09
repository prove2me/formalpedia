-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.a_plus_b_eq_2k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:32.300486+00:00
-- url     : https://prove2.me/submissions/ce326423-62af-4936-8b9b-8502ea581c2c

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.a + P.b = 2 * P.k := by
  unfold PinchParams.a PinchParams.b PinchParams.k
  rw [← Nat.mul_add, Nat.mul_left_comm]
  congr 1
  omega
