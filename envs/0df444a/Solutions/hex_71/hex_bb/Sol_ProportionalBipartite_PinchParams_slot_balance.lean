-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.slot_balance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:44:18.937502+00:00
-- url     : https://prove2.me/submissions/8dd642f6-083a-4705-86c1-3840ee177c07

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.b * (P.k - P.q) = P.k * P.p := by
  unfold PinchParams.b PinchParams.k PinchParams.q PinchParams.p
  rw [show P.pow2 * (P.u + P.v + 1) - (P.u + P.v + 1) = (P.pow2 - 1) * (P.u + P.v + 1) by rw [Nat.sub_mul, Nat.one_mul]]
  simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
