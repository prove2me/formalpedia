-- Prove2me | solution 1 for BinaryTrinomials.T04_M_mod_sixteen_eq_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:45:02.344708+00:00
-- url     : https://prove2.me/submissions/766cb14d-cd8b-4307-a9da-641d164d4e98

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
open BinaryTrinomials

theorem solution (k : Nat) (hk : 2 ≤ k) : M_mod k % 16 = 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  simp only [M_mod, pow4]
  omega
