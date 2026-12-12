-- Prove2me | solution 3 for ShiftedSemigroupCore.listSum_le_mul_pred
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:01:38.31103+00:00
-- url     : https://prove2.me/submissions/656a2f3b-670c-4bf8-894e-91aedf69915f

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {c : Nat} (xs : List Nat)
    (hb : ∀ b ∈ xs, b ≤ c - 1) : listSum xs ≤ xs.length * (c - 1) := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    have hx : x ≤ c - 1 := hb x (by simp)
    have hxs : listSum xs ≤ xs.length * (c - 1) := ih (fun b h => hb b (by simp [h]))
    have hmul : (xs.length + 1) * (c - 1) = xs.length * (c - 1) + (c - 1) :=
      Nat.succ_mul xs.length (c - 1)
    simp only [listSum, List.length_cons]
    omega
