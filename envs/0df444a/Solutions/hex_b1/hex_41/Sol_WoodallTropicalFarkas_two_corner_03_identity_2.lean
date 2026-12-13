-- Prove2me | solution 2 for WoodallTropicalFarkas.two_corner_03_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.518317+00:00
-- url     : https://prove2.me/submissions/992c5c94-9cb8-4384-a47c-5851708b3b2c

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution
    (m03 m30 m31 m32 n3 c30 c31 c32 b1 b2 b3 : Int)
    (hs3 : m30 + m31 + m32 + (3 * b3 - m03) = 3 * n3 + 4 * (c30 + c31 + c32)) :
    (m30 + m31 + m32) + (b1 + b2 + 2 * b3) - (2 * n3 + 3 * c30 + 3 * c31 + 2 * c32) =
    ((n3 + c30 + c31 + 2 * c32) - b3 + m03) + b1 + b2 := by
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
