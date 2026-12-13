-- Prove2me | solution 2 for CliffordSchurWeyl.thm17_parity_obstruction_k6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.378757+00:00
-- url     : https://prove2.me/submissions/e99ed4b2-c086-4ac7-97fe-d553c6c18d9b

import Mathlib
import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl
theorem solution (n1 n2 n3 n4 : Int) (hsum : n1 + n2 + n3 + n4 = 6) :
    let s1 := (n1 + n2) - (n3 + n4)
    let s2 := (n1 + n3) - (n2 + n4)
    let s3 := (n1 + n4) - (n2 + n3)
    s1 + s2 + s3 = 4 * n1 - 6 ∧ ¬(s1 = 0 ∧ s2 = 0 ∧ s3 = 0) := by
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
