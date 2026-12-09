-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.pow2_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:05.697277+00:00
-- url     : https://prove2.me/submissions/9ea7aaef-2db0-43b6-b04d-41e6dab49172

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : 2 ≤ P.pow2 := by
  unfold PinchParams.pow2
  rw [Nat.pow_succ]
  have := Nat.one_le_two_pow (n := P.r)
  omega
