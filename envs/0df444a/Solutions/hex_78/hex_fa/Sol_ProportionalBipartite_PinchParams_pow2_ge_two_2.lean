-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.pow2_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:43:33.823812+00:00
-- url     : https://prove2.me/submissions/b2122647-8baf-4182-bb73-d340310f5762

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : 2 ≤ P.pow2 := by
  unfold pow2
  have h : 1 ≤ 2 ^ P.r := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega
