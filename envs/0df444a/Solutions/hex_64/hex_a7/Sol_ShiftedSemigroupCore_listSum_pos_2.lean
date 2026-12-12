-- Prove2me | solution 2 for ShiftedSemigroupCore.listSum_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:43:27.220707+00:00
-- url     : https://prove2.me/submissions/536c653c-c6fe-4006-8b4b-00aae6f46bdc

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore
theorem solution {xs : List Nat} (hne : xs ≠ [])
    (hpos : ∀ b ∈ xs, 1 ≤ b) : 1 ≤ listSum xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x t =>
    have := hpos x (by simp)
    simp only [listSum]; omega
