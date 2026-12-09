-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.k_ge_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:29.624527+00:00
-- url     : https://prove2.me/submissions/01f5202e-0a16-42ce-9add-2a27aa2b8a71

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : 4 ≤ P.k := by
  unfold PinchParams.k
  have h2 : 2 ≤ P.pow2 := by
    unfold PinchParams.pow2
    rw [Nat.pow_succ]
    have := Nat.one_le_two_pow (n := P.r)
    omega
  have := P.huv
  have h3 : 2 ≤ P.u + P.v + 1 := by omega
  exact Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul h2 h3)
