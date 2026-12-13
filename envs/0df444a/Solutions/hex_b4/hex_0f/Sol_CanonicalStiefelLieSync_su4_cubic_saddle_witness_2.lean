-- Prove2me | solution 2 for CanonicalStiefelLieSync.su4_cubic_saddle_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.5596+00:00
-- url     : https://prove2.me/submissions/df72bfaa-a905-4095-a92a-69c94e1143d5

import Mathlib
import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5
theorem solution :
    (3 + (-1) + (-1) + (-1) = (0 : Int)) ∧
    (3 * 3 + (-1) * (-1) + (-1) * (-1) + (-1) * (-1) = (12 : Int)) ∧
    (3 * 3 * 3 + (-1) * (-1) * (-1) + (-1) * (-1) * (-1) + (-1) * (-1) * (-1) = (24 : Int)) ∧
    ((-1 - 0) ^ 3 + (-2 - (-1)) ^ 3 + (0 - (-2)) ^ 3 + (0 - 0) ^ 3 = (6 : Int)) := by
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
