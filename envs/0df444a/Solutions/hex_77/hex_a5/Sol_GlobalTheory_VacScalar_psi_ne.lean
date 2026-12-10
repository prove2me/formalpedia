-- Prove2me | solution 1 for GlobalTheory.VacScalar.psi_ne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:40:28.355946+00:00
-- url     : https://prove2.me/submissions/ee281452-8996-49b4-8d95-b8853c1a3aa7

import Mathlib

theorem solution {A : Type} [AddGroup A] (ψ : AddChar A ℂ) (a : A) : ψ a ≠ 0 := by
  intro h
  have h1 := AddChar.map_add_eq_mul ψ a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h1
  exact one_ne_zero h1
