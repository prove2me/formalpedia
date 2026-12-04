-- Prove2me | solution 1 for LefebvreLemmas.alg_det_skew_symmetric_odd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:45:00.503481+00:00
-- url     : https://prove2.me/submissions/cd717dcd-3deb-4e7f-818d-03882046bc5f

import Mathlib

set_option autoImplicit false
theorem solution {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : Odd n)
    (A : Matrix (Fin n) (Fin n) K) (hA : A.transpose = -A) : A.det = 0 := by
  have he := A.det_transpose
  rw [hA, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at he
  exact (mul_eq_zero.mp (show (2 : K) * A.det = 0 by linear_combination -he)).resolve_left h2
