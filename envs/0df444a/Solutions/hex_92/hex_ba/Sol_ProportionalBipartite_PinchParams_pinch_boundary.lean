-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.pinch_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:44:18.265951+00:00
-- url     : https://prove2.me/submissions/a6f43d0f-5848-49cf-9870-acded094099f

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : 2 * (P.q - P.j0) + P.p = P.b - 1 := by
  unfold PinchParams.q PinchParams.j0 PinchParams.p PinchParams.b
  have h2 : 2 ≤ P.pow2 := by unfold PinchParams.pow2; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := P.r); omega
  have e : P.pow2 * (2 * P.v + 1) = (P.pow2 - 1) * (2 * P.v + 1) + (2 * P.v + 1) := by
    rw [Nat.sub_mul, Nat.one_mul]; have : 2 * P.v + 1 ≤ P.pow2 * (2 * P.v + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega
