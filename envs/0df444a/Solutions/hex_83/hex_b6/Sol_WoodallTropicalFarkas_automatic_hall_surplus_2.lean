-- Prove2me | solution 2 for WoodallTropicalFarkas.automatic_hall_surplus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:06.022759+00:00
-- url     : https://prove2.me/submissions/a9971410-6709-46af-a63e-48172948c2f3

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution (a1 a2 b bPriv cA2 : Int)
    (hpriv : b - bPriv <= a1)
    (hmdicut : a2 - bPriv + cA2 >= 1) :
    (a1 + a2) - b + cA2 >= 1 := by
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
