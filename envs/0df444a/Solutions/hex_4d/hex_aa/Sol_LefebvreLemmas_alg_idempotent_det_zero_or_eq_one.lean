-- Prove2me | solution 1 for LefebvreLemmas.alg_idempotent_det_zero_or_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:51:15.774857+00:00
-- url     : https://prove2.me/submissions/115a5d90-afe8-412d-b426-53e41f05b6ca

import Mathlib

set_option autoImplicit false
theorem solution {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : A * A = A) : A.det = 0 ∨ A = 1 := by
  by_cases hd : A.det = 0
  · exact Or.inl hd
  · right
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)
    exact hu.mul_left_cancel (show A * A = A * 1 by simpa using hA)
