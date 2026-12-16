-- Prove2me | solution 1 for Sublemma.MO.mo_141322
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:33:15.093042+00:00
-- url     : https://prove2.me/submissions/9dd5841c-f35d-485f-a874-180f943295a4

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution :
  let w (a : ℝ) (k : ℕ) : ℝ := if k = 0 then a else a ^ 2
  let M (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j =>
      if (j : ℕ) = (i : ℕ) + 1 then w a i
      else if (i : ℕ) = (j : ℕ) + 1 then w a j
      else 0
  ∀ a x : ℝ,
    (Matrix.scalar (Fin 3) x - M 3 a).det = x ^ 3 - (a ^ 2 + a ^ 4) * x ∧
    (Matrix.scalar (Fin 4) x - M 4 a).det = x ^ 4 - (a ^ 2 + 2 * a ^ 4) * x ^ 2 + a ^ 6 := by
  intro w M a x
  constructor
  · rw [Matrix.det_fin_three]
    simp [M, w]
    ring
  · rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, M, w,
      Matrix.diagonal_apply, Fin.succAbove]
    ring
