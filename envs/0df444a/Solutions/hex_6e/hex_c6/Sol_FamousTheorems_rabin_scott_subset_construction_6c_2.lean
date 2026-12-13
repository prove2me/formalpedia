-- Prove2me | solution 2 for FamousTheorems.rabin_scott_subset_construction_6c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T14:28:05.688111+00:00
-- url     : https://prove2.me/submissions/d1f7dc03-7b3a-4f2f-b220-f9b85c0b3cab

import Mathlib
theorem solution {α σ : Type*} (M : NFA α σ) : M.toDFA.accepts = M.accepts := by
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
