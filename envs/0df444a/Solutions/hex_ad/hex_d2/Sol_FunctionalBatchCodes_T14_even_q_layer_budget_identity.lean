-- Prove2me | solution 1 for FunctionalBatchCodes.T14_even_q_layer_budget_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:15:58.107438+00:00
-- url     : https://prove2.me/submissions/45b875bb-fd92-466c-8430-5ea2c694cfbc

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q h : Nat) (hq : 2 ≤ q) :
    (q - 2) * (h + 1) + 2 * h = q * h + q - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add]
  omega
