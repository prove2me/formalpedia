-- Prove2me | solution 1 for ShiftedSemigroupCore.listSum_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:40.100543+00:00
-- url     : https://prove2.me/submissions/5ab8a643-a760-4dde-a130-cddae2beee90

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {xs : List Nat} (hne : xs ≠ [])
    (hpos : ∀ b ∈ xs, 1 ≤ b) : 1 ≤ listSum xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x t =>
    have := hpos x (by simp)
    simp only [listSum]
    omega
