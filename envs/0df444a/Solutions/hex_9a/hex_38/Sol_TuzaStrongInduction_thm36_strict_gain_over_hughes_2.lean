-- Prove2me | solution 2 for TuzaStrongInduction.thm36_strict_gain_over_hughes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:24.30083+00:00
-- url     : https://prove2.me/submissions/48442c3e-f290-43bf-89e8-f689c046f88e

import Mathlib
import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction
theorem solution :
    -- 81/29 - 1349/1000000 = 80960879 / 29000000
    -- Check 72 * 80960879 > 29000000 * (439 - sqrt(56641))
    -- <=> (29000000 * 439 - 72 * 80960879)^2 < 29000000^2 * 56641
    (29000000 * 439 - 72 * 80960879) > 0 ∧
    (29000000 * 439 - 72 * 80960879) * (29000000 * 439 - 72 * 80960879) <
      (29000000 : Int) * 29000000 * D := by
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
