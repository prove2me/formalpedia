-- Prove2me | solution 1 for LefebvreLemmas.alg_trace_sq_skew_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:46:37.026479+00:00
-- url     : https://prove2.me/submissions/a83170a0-3079-4c4c-ab2b-35c045091eef

import Mathlib

set_option autoImplicit false
theorem solution {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : A.transpose = -A) :
    (A * A).trace ≤ 0 := by
  classical
  have he (i j : n) : A j i = -A i j := congrArg (fun M : Matrix n n ℝ => M i j) hA
  unfold Matrix.trace
  apply Finset.sum_nonpos
  intro i hi
  change (∑ j, A i j * A j i) ≤ 0
  apply Finset.sum_nonpos
  intro j hj
  rw [he i j]
  nlinarith [sq_nonneg (A i j)]
