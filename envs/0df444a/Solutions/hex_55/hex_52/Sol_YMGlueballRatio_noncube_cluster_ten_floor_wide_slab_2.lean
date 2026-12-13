-- Prove2me | solution 2 for YMGlueballRatio.noncube_cluster_ten_floor_wide_slab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:22.162128+00:00
-- url     : https://prove2.me/submissions/5cce72f6-0166-43ac-8b51-84670b7779fd

import Mathlib
import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio
theorem solution (st y0 y1 : Nat) (hst : st >= 6)
    (hy0 : 4 * y0 >= st) (hy1 : 4 * y1 >= st) : st + y0 + y1 >= 10 := by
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
