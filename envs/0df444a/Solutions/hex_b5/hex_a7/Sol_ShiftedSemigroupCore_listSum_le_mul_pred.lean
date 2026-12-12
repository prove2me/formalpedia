-- Prove2me | solution 1 for ShiftedSemigroupCore.listSum_le_mul_pred
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:48.880712+00:00
-- url     : https://prove2.me/submissions/7c2f58bd-5347-4554-b9fc-3022eb4ab578

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {c : Nat} (xs : List Nat)
    (hb : ∀ b ∈ xs, b ≤ c - 1) : listSum xs ≤ xs.length * (c - 1) := by
  induction xs with
  | nil => simp [listSum]
  | cons x t ih =>
    have h1 := hb x (by simp)
    have h2 := ih (fun b hb2 => hb b (by simp [hb2]))
    simp only [listSum, List.length_cons]
    nlinarith
