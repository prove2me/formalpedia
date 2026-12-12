-- Prove2me | solution 2 for ShiftedSemigroupCore.listSum_le_mul_pred
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:45:32.40204+00:00
-- url     : https://prove2.me/submissions/f9e574b1-7a31-4d8c-b384-964961aa46e9

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore
theorem solution {c : Nat} (xs : List Nat)
    (hb : ∀ b ∈ xs, b ≤ c - 1) : listSum xs ≤ xs.length * (c - 1) := by
  induction xs with
  | nil => simp [listSum]
  | cons x t ih =>
    have h1 := hb x (by simp)
    have h2 := ih (fun b hb' => hb b (by simp [hb']))
    simp only [listSum, List.length_cons]
    rw [Nat.add_mul]; omega
