-- Prove2me | solution 2 for BlockCutTreeSNFCore.thm6_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.757647+00:00
-- url     : https://prove2.me/submissions/aa83906f-5880-48a7-9619-c4c46a93e5dc

import Mathlib
import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore
theorem solution :
    (15 * 80 = 1200 ∧ 16 * 80 = 1280) ∧
    (44 * 192 = 8448 ∧ 48 * 192 = 9216) ∧
    (128 * 448 = 57344 ∧ 144 * 448 = 64512) ∧
    (54 * 1024 = 55296 ∧ 64 * 1024 = 65536) ∧
    (1168 * 11264 = 13156352 ∧ 1536 * 11264 = 17301504) ∧
    (2 * 4 * 5 + 3 * 3 * 5 + 4 * 3 * 4 = 133) := by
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
