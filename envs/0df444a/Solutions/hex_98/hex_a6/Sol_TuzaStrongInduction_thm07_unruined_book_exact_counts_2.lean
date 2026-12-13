-- Prove2me | solution 2 for TuzaStrongInduction.thm07_unruined_book_exact_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:44.778555+00:00
-- url     : https://prove2.me/submissions/bb8e700c-0bbb-4672-9f7d-fbef3b84baf0

import Mathlib
import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction
theorem solution :
    countBool3 unruinedSpineAdded = 3 ∧
    countBool3 unruinedOppAdded = 3 ∧
    countBool3 unruinedSpineAdded + countBool3 unruinedOppAdded = 6 := by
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
