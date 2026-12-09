-- Prove2me | solution 1 for Cao2026.lemma32
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:05:31.391166+00:00
-- url     : https://prove2.me/submissions/195746b5-44af-4e82-9c02-402724be1f11

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib
open Cao2026

open Polynomial Matrix in
theorem solution : D5.charpoly = C (1 / 65536 : ℝ) * ((X - 1) * Q5) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.sum_univ_zero, Matrix.det_fin_zero]
  simp [charmatrix_apply, D5, Q5, Fin.succAbove, Fin.lt_def, Matrix.submatrix, Matrix.one_apply]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg, eval_one, eval_ofNat]
  ring


