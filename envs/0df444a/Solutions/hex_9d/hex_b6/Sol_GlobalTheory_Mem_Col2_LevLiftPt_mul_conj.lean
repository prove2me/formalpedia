-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevLiftPt.mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T22:18:59.854999+00:00
-- url     : https://prove2.me/submissions/deda9a82-8e29-4408-8488-7121a6918ecb

import Mathlib.Algebra.Group.Basic

set_option autoImplicit false

theorem solution {G : Type} [Group G] (y x k : G) :
    y * k * (k⁻¹ * x * k) = y * x * k := by
  simp only [mul_assoc, mul_inv_cancel_left]
