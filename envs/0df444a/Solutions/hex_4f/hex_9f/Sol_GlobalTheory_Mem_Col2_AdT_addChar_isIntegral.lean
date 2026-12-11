-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.addChar_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:15:40.715534+00:00
-- url     : https://prove2.me/submissions/1d554d39-1be7-4633-8b57-edb1b217ddfe

import Mathlib

theorem solution {A : Type} [AddCommGroup A] [Finite A] {K : Type} [Field K] (ψ : AddChar A K) (y : A) :
    IsIntegral ℤ (ψ y) := by
  classical
  have := Fintype.ofFinite A
  have h : (ψ y) ^ (Fintype.card A) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have h2 : IsIntegral ℤ ((ψ y) ^ (Fintype.card A)) := by rw [h]; exact isIntegral_one
  exact IsIntegral.of_pow Fintype.card_pos h2
