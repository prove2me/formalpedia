-- Prove2me | solution 1 for Airr_84YTFB.thm21_casimir_and_telescoping_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:05:00.828363+00:00
-- url     : https://prove2.me/submissions/74fd6dfd-c035-4ff0-aaa3-7b56ecf112c3

import Theorems.hex_30.hex_8d.Thm_Airr_84YTFB_casimir_shift_le

open Airr_84YTFB

theorem solution :
    (∀ k : Nat, (k + 4) * (k + 4) < 2 * (k + 2) * (k + 5) + 1) ∧
    (1 + 2 + 3 + 4 + 5 + 6 = 21) ∧
    (∀ r d : Nat, 1 ≤ (r + 1) * (d + 1)) := by
  refine ⟨?_, rfl, ?_⟩
  · intro k
    exact Nat.lt_succ_of_le (casimir_shift_le k)
  · intro r d
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le r)) (Nat.succ_le_succ (Nat.zero_le d))
