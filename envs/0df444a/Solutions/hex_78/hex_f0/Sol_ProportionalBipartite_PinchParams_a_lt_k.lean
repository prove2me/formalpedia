-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.a_lt_k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:43:29.231705+00:00
-- url     : https://prove2.me/submissions/9d3f287e-5c9b-4348-987a-bd80310ec799

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.a < P.k := by
  unfold PinchParams.a PinchParams.k
  have h2 : 0 < P.pow2 := by unfold PinchParams.pow2; exact Nat.two_pow_pos _
  have := P.huv
  exact Nat.mul_lt_mul_of_pos_left (by omega) h2
