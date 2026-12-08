-- Prove2me | solution 1 for Sabau2026.modes_invertible
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:27.505886+00:00
-- url     : https://prove2.me/submissions/c5742b61-5b2d-4b63-acb6-cb8603ab48f7

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

theorem solution (σ : Fin 3 → Bool) : (-1 + diagOf σ * W0).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [diagOf, W0, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> norm_num


