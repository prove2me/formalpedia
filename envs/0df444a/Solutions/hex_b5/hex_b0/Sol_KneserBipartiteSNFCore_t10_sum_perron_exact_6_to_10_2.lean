-- Prove2me | solution 2 for KneserBipartiteSNFCore.t10_sum_perron_exact_6_to_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:01.022763+00:00
-- url     : https://prove2.me/submissions/1fcc738e-9174-41f4-869e-1a5f2f805067

import Mathlib
import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore
theorem solution :
    (3 * 36 + 30 - 16) / 2 = 61 ∧
    (3 * 49 + 35 - 16) / 2 = 83 ∧
    (3 * 64 + 40 - 16) / 2 = 108 ∧
    (3 * 81 + 45 - 16) / 2 = 136 ∧
    (3 * 100 + 50 - 16) / 2 = 167 := by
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
