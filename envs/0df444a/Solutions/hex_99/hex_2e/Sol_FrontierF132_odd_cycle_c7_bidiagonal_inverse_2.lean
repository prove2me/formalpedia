-- Prove2me | solution 2 for FrontierF132.odd_cycle_c7_bidiagonal_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.135752+00:00
-- url     : https://prove2.me/submissions/b05f807f-9197-4ea9-be54-000b8c2d604b

import Mathlib
theorem solution :
    let t00 : Int := 1; let t01 : Int := 1; let t02 : Int := 0
    let t10 : Int := 0; let t11 : Int := 1; let t12 : Int := 1
    let t20 : Int := 0; let t21 : Int := 0; let t22 : Int := 1
    let i00 : Int := 1; let i01 : Int := -1; let i02 : Int := 1
    let i10 : Int := 0; let i11 : Int := 1; let i12 : Int := -1
    let i20 : Int := 0; let i21 : Int := 0; let i22 : Int := 1
    t00 * i00 + t01 * i10 + t02 * i20 = 1 ∧
    t00 * i01 + t01 * i11 + t02 * i21 = 0 ∧
    t00 * i02 + t01 * i12 + t02 * i22 = 0 ∧
    t10 * i01 + t11 * i11 + t12 * i21 = 1 ∧
    t10 * i02 + t11 * i12 + t12 * i22 = 0 ∧
    t20 * i02 + t21 * i12 + t22 * i22 = 1 := by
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
