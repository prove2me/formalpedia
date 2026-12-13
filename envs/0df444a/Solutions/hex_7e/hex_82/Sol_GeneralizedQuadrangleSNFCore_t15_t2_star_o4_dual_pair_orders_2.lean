-- Prove2me | solution 2 for GeneralizedQuadrangleSNFCore.t15_t2_star_o4_dual_pair_orders
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:30.564537+00:00
-- url     : https://prove2.me/submissions/806920be-cb48-420c-a9fb-1b396c1b5297

import Mathlib
import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore
theorem solution :
    gqOrder 3 5 = 64 ∧ gqOrder 5 3 = 96 ∧
    gqOrder 2 4 = 27 ∧ gqOrder 4 2 = 45 := by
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
