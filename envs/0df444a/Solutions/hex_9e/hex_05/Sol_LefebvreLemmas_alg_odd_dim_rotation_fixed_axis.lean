-- Prove2me | solution 1 for LefebvreLemmas.alg_odd_dim_rotation_fixed_axis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:46:04.671256+00:00
-- url     : https://prove2.me/submissions/52b668aa-a717-43b2-8d1d-0db83264f217

import Mathlib

set_option autoImplicit false
theorem solution {n : ℕ} (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A.transpose = 1)
    (hdet : A.det = 1) : (A - 1).det = 0 := by
  have hm : A * (A - 1).transpose = -(A - 1) := by
    simp [Matrix.transpose_sub, mul_sub, hA]
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul, Matrix.det_transpose, hdet, one_mul, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at hd
  linarith
