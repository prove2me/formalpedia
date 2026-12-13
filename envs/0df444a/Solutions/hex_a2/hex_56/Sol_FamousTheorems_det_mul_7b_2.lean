-- Prove2me | solution 2 for FamousTheorems.det_mul_7b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:01:35.729571+00:00
-- url     : https://prove2.me/submissions/168904cd-f0ff-4b18-9b84-3703bafae9b2

import Mathlib
theorem solution {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R] (M N : Matrix n n R) :
    (M * N).det = M.det * N.det := by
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
