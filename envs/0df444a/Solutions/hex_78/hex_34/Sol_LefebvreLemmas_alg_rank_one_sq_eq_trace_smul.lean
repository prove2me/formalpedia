-- Prove2me | solution 1 for LefebvreLemmas.alg_rank_one_sq_eq_trace_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:45:58.082813+00:00
-- url     : https://prove2.me/submissions/14a965b6-c929-4524-a556-6868a93f4afd

import Mathlib

set_option autoImplicit false
theorem solution {R : Type*} [CommRing R] {n : Type*} [Fintype n] (u v : n → R) :
    Matrix.vecMulVec u v * Matrix.vecMulVec u v
      = (Matrix.vecMulVec u v).trace • Matrix.vecMulVec u v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring
