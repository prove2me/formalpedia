-- Prove2me | solution 1 for LefebvreLemmas.alg_sq_eq_neg_one_even_dim
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:45:04.833484+00:00
-- url     : https://prove2.me/submissions/2b1e0956-edbe-433b-848e-c381eec7cfa6

import Mathlib

set_option autoImplicit false
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A = -1) : Even n := by
  by_contra hn
  have ho : Odd n := Nat.not_even_iff_odd.mp hn
  have hd := congrArg Matrix.det hA
  simp only [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, ho.neg_one_pow, mul_one] at hd
  nlinarith [sq_nonneg A.det]
