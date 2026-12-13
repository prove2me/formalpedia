-- Prove2me | solution 2 for ImmanantHermiteWronskian.thm27_schur_degree_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:41.314671+00:00
-- url     : https://prove2.me/submissions/864bd282-49d2-4916-8839-1f4360b7f613

import Mathlib
import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian
theorem solution (k1 k2 : Nat) (hlt : k1 < k2) :
    2 * (k1 / 2) ≠ 2 * (k2 / 2) ∨ (k1 = 2 * (k1 / 2) ∧ k2 = 2 * (k1 / 2) + 1) := by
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
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
