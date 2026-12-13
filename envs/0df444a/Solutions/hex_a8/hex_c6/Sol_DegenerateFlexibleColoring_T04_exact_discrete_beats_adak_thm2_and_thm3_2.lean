-- Prove2me | solution 2 for DegenerateFlexibleColoring.T04_exact_discrete_beats_adak_thm2_and_thm3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.999746+00:00
-- url     : https://prove2.me/submissions/b10f2c58-6a07-4a1d-877a-314e97f490ed

import Mathlib
import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring
theorem solution :
    sharpMinCutAllS 8 15 3 = true ∧
    sharpMinCutAllS 10 18 5 = true ∧
    sharpMinCutAllS 11 20 4 = true ∧
    sharpMinCutAllS 13 23 5 = true ∧
    sharpMinCutAllS 14 25 5 = true ∧
    sharpMinCutAllS 16 28 6 = true ∧
    sharpMinCutAllS 17 30 5 = true ∧
    sharpMinCutAllS 19 33 7 = true := by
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
