-- Prove2me | solution 2 for Erdos624.clipping_capacity_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:14:32.584846+00:00
-- url     : https://prove2.me/submissions/356cbaca-a6fd-4493-aba4-6b82649f7b8b

import Mathlib
open Finset
theorem solution (cap raw newRaw minimal : ℕ)
    (h1 : minimal ≤ newRaw) (h2 : newRaw ≤ raw) (h3 : raw ≤ cap) :
    cap - minimal = (cap - raw) + (raw - newRaw) + (newRaw - minimal) := by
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
