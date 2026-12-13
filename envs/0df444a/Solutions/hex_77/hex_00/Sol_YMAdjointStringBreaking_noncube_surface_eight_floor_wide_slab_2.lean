-- Prove2me | solution 2 for YMAdjointStringBreaking.noncube_surface_eight_floor_wide_slab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:38.524065+00:00
-- url     : https://prove2.me/submissions/92671c56-0c04-46f0-bf49-744a493a39f6

import Mathlib
import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking
theorem solution (s0 y0 y1 : Nat)
    (hs : 6 <= s0) (h0 : 1 <= y0) (h1 : 1 <= y1) : 8 <= s0 + y0 + y1 := by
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
