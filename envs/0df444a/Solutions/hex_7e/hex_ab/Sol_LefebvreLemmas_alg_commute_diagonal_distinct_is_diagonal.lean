-- Prove2me | solution 1 for LefebvreLemmas.alg_commute_diagonal_distinct_is_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:45:42.105597+00:00
-- url     : https://prove2.me/submissions/142e6c51-fce6-4a4f-99a8-2cc8296bab9d

import Mathlib

set_option autoImplicit false
theorem solution {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (d : n → K)
    (hd : Function.Injective d) (A : Matrix n n K)
    (h : A * Matrix.diagonal d = Matrix.diagonal d * A) :
    A = Matrix.diagonal (fun i => A i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    have he := congrArg (fun M : Matrix n n K => M i j) h
    change (A * Matrix.diagonal d) i j = (Matrix.diagonal d * A) i j at he
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    exact (mul_eq_zero.mp (show A i j * (d j - d i) = 0 by linear_combination he)).resolve_right (sub_ne_zero.mpr (fun e => hij (hd e.symm)))
