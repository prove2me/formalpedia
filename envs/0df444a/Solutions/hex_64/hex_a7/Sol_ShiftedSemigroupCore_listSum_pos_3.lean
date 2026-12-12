-- Prove2me | solution 3 for ShiftedSemigroupCore.listSum_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:01:55.079926+00:00
-- url     : https://prove2.me/submissions/5a76dba0-f443-4e77-80fd-94f11d636533

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {xs : List Nat} (hne : xs ≠ [])
    (hpos : ∀ b ∈ xs, 1 ≤ b) : 1 ≤ listSum xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    have hx := hpos x (by simp)
    simp only [listSum]
    omega
