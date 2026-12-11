-- Prove2me | solution 2 for FunctionalBatchCodes.T14_even_q_layer_budget_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:17:51.550012+00:00
-- url     : https://prove2.me/submissions/ddc2149b-29a5-4443-96d9-8f2a3231df35

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q h : Nat) (hq : 2 ≤ q) :
    (q - 2) * (h + 1) + 2 * h = q * h + q - 2 := by
  rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul]
  have h2h : 2 * h ≤ q * h := Nat.mul_le_mul_right h hq
  omega
