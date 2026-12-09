-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.pinch_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:46:00.672838+00:00
-- url     : https://prove2.me/submissions/7bc01be2-02c3-42fd-a29b-fa706378639a

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : 2 * (P.q - P.j0) + P.p = P.b - 1 := by
  unfold q j0 p b
  have hp := P.pow2_ge_two
  have hsub : P.u + P.v + 1 - (P.u + 1) = P.v := by omega
  rw [hsub]
  have hmul : (P.pow2 - 1) * (2 * P.v + 1) + (2 * P.v + 1) = P.pow2 * (2 * P.v + 1) := by
    calc (P.pow2 - 1) * (2 * P.v + 1) + (2 * P.v + 1)
        = (P.pow2 - 1) * (2 * P.v + 1) + 1 * (2 * P.v + 1) := by rw [Nat.one_mul]
      _ = ((P.pow2 - 1) + 1) * (2 * P.v + 1) := by rw [← Nat.add_mul]
      _ = P.pow2 * (2 * P.v + 1) := by rw [Nat.sub_add_cancel (by omega)]
  omega
