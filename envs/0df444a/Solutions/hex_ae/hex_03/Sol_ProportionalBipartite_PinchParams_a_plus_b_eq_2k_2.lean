-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.a_plus_b_eq_2k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:44:07.618795+00:00
-- url     : https://prove2.me/submissions/3014c9e5-3c71-4d51-b6b6-93662caf9ef4

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.a + P.b = 2 * P.k := by
  unfold a b k
  have h1 : P.pow2 * (2 * P.u + 1) + P.pow2 * (2 * P.v + 1)
      = P.pow2 * ((2 * P.u + 1) + (2 * P.v + 1)) := (Nat.mul_add P.pow2 (2 * P.u + 1) (2 * P.v + 1)).symm
  have h2 : (2 * P.u + 1) + (2 * P.v + 1) = 2 * (P.u + P.v + 1) := by omega
  rw [h1, h2, ← Nat.mul_assoc, Nat.mul_comm P.pow2 2, Nat.mul_assoc]
