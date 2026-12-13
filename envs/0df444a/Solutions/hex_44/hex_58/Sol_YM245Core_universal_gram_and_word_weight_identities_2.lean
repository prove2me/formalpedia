-- Prove2me | solution 2 for YM245Core.universal_gram_and_word_weight_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:09.300499+00:00
-- url     : https://prove2.me/submissions/e0c823fa-f471-4ad7-865c-e7a318cb902d

import Mathlib
import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core
theorem solution :
    8 * 2 = 16 ∧
    1 + 3 + 3 + 1 = 8 ∧
    (2 + 4 + 4 + 4 + 6 + 6 + 6 + 8) = 40 ∧
    1 + 12 + 3 = 16 ∧
    106 = 2 * 53 ∧
    106 - 19 = 87 ∧
    292 = 4 * 73 ∧
    292 - 55 = 237 := by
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
