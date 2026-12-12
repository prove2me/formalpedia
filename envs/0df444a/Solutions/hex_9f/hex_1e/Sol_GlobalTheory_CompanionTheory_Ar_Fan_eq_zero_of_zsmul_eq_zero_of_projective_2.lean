-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Fan.eq_zero_of_zsmul_eq_zero_of_projective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:31:49.30895+00:00
-- url     : https://prove2.me/submissions/7c78bbd0-76e0-4457-93c7-df7f55410c1b

import Mathlib
theorem solution {O : Type} [CommRing O] [IsDomain O] [CharZero O] {P : Type}
    [AddCommGroup P] [Module O P] [Module.Projective O P] {n : ℤ} (hn : n ≠ 0) {z : P} (h : n • z = 0) : z = 0 := by
  have hn' : (n : O) ≠ 0 := by exact_mod_cast hn
  have h2 : (n : O) • z = 0 := by rw [Int.cast_smul_eq_zsmul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left hn'
