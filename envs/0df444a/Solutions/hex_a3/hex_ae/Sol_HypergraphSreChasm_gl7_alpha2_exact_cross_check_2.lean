-- Prove2me | solution 2 for HypergraphSreChasm.gl7_alpha2_exact_cross_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.261053+00:00
-- url     : https://prove2.me/submissions/084c7aee-b621-4798-95a8-ec087c09a237

import Mathlib
import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm
theorem solution :
    (1 * 16384 + 11811 * 5632 + 2314956 * 2944 + 45354240 * 1936
      + 59527440 * 1600 + 21165312 * 1264 + 1763776 * 2272 + 2222357760 * 1264
      + 17778862080 * 928 + 238109760 * 928 + 444471552 * 592
      + 13545799680 * 760 : Nat) * 262144 = 2 ^ 35 * 16384 * 14113 := by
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
