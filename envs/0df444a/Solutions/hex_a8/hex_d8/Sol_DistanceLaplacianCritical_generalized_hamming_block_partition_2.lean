-- Prove2me | solution 2 for DistanceLaplacianCritical.generalized_hamming_block_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:45.604706+00:00
-- url     : https://prove2.me/submissions/8c1b20c3-bafb-409f-a8d1-d9b3a1e21def

import Mathlib
import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical
theorem solution (d sumExcess N : Nat)
    (h : 2 ^ d + 2 ^ (d - 1) * sumExcess ≤ N) :
    2 ^ d + 2 ^ (d - 1) * sumExcess + (N - 2 ^ d - 2 ^ (d - 1) * sumExcess) = N := by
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
