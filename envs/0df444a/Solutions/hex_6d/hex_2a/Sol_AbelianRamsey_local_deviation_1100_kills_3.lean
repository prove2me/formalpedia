-- Prove2me | solution 3 for AbelianRamsey.local_deviation_1100_kills
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.562185+00:00
-- url     : https://prove2.me/submissions/7397e466-0832-4c2d-afa3-7915f4dbba9d

import Mathlib
import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey
theorem solution :
    hasAp3List [0, 0, 1, 1, 0, 1] = true ∧
    hasAp3List [1, 1, 0, 0, 1, 0] = true ∧
    (∀ b : Bool, hasAp3List [1, 1, 0, 0, 1, 1, 0, 0, 0, if b then 1 else 0] = true) ∧
    (∀ b : Bool, hasAp3List [0, 0, 1, 1, 0, 0, 1, 1, 1, if b then 1 else 0] = true) := by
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
