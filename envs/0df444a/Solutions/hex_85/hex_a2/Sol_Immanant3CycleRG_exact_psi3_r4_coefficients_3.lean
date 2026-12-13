-- Prove2me | solution 3 for Immanant3CycleRG.exact_psi3_r4_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:05.74282+00:00
-- url     : https://prove2.me/submissions/c3e04176-6c4c-4445-a5dc-059ec0133f18

import Mathlib
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG
theorem solution :
    (2 * 240 * (-48 : Int) = (-30) * 768) ∧
    (4 * 16800 * (0 : Int) = 0) ∧
    (8 * 22400 * (-6 : Int) = (-1400) * 768) := by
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
