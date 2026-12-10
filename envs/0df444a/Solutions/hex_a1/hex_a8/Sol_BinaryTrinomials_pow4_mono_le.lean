-- Prove2me | solution 1 for BinaryTrinomials.pow4_mono_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:44:55.627433+00:00
-- url     : https://prove2.me/submissions/982d3fe9-785c-4d7e-a96d-f9d9ab967383

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
open BinaryTrinomials

theorem solution (a b : Nat) (h : a ≤ b) : pow4 a ≤ pow4 b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [← Nat.add_assoc]; simp only [pow4]; omega
