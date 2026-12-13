-- Prove2me | solution 2 for ThresholdTwinSNFCore.adj_dim_partition_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:21.424804+00:00
-- url     : https://prove2.me/submissions/9f87ce95-a37f-46ef-af54-04ce2fb96452

import Mathlib
import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore
theorem solution (A B r : Nat) (hr : 1 ≤ r) (hA : r - 1 ≤ A) (hB : 1 ≤ B) :
    (B - 1) + r + (A - (r - 1)) = A + B := by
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
