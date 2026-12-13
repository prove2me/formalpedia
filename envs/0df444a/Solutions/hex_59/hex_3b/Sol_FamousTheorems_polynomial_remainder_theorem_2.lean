-- Prove2me | solution 2 for FamousTheorems.polynomial_remainder_theorem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:02:09.605469+00:00
-- url     : https://prove2.me/submissions/1741b648-fa5f-4369-ad4b-7307591ff65d

import Mathlib
theorem solution {R : Type*} [CommRing R] (p : Polynomial R) (a : R) :
    p.modByMonic (Polynomial.X - Polynomial.C a) = Polynomial.C (p.eval a) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop
