-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.slot_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:45:26.513069+00:00
-- url     : https://prove2.me/submissions/50722569-c308-4313-8156-5f6260826745

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_05.hex_9a.Thm_ProportionalBipartite_PinchParams_k_sub_q_eq

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.b * (P.k - P.q) = P.k * P.p := by
  rw [P.k_sub_q_eq]
  unfold b k p
  calc P.pow2 * (2 * P.v + 1) * ((P.pow2 - 1) * (P.u + P.v + 1))
      = P.pow2 * ((2 * P.v + 1) * ((P.pow2 - 1) * (P.u + P.v + 1))) := by rw [Nat.mul_assoc]
    _ = P.pow2 * (((2 * P.v + 1) * (P.pow2 - 1)) * (P.u + P.v + 1)) := by rw [Nat.mul_assoc]
    _ = P.pow2 * (((P.pow2 - 1) * (2 * P.v + 1)) * (P.u + P.v + 1)) := by rw [Nat.mul_comm (2 * P.v + 1) (P.pow2 - 1)]
    _ = P.pow2 * ((P.u + P.v + 1) * ((P.pow2 - 1) * (2 * P.v + 1))) := by rw [Nat.mul_comm ((P.pow2 - 1) * (2 * P.v + 1)) (P.u + P.v + 1)]
    _ = P.pow2 * (P.u + P.v + 1) * ((P.pow2 - 1) * (2 * P.v + 1)) := by rw [← Nat.mul_assoc]
