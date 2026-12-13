-- Prove2me | solution 2 for HypercubeStarConesSNF.hyp_star_strong_sporadic_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.434074+00:00
-- url     : https://prove2.me/submissions/c0505feb-557f-4037-ab68-35592ceb535c

import Mathlib
theorem solution :
    let bd2 := fun (a eps d m : Int) =>
      let c_th := d
      let b_th := d + 1
      let p2 : Int := 2 ^ d.toNat
      let m00 := (2 - eps) * (a - 1)
      let m01 := p2
      let m02 := p2 * m
      let m10 := a
      let m11 := 2 * p2 - c_th - 2
      let m12 := 2 * p2 * m - b_th * m
      let m20 := a
      let m21 := 2 * p2 - b_th
      let m22 := 2 * p2 * m - c_th - 2
      m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) + m02 * (m10 * m21 - m11 * m20)
    bd2 1 0 2 2 = 0 ∧ bd2 5 0 2 3 = 0 ∧ bd2 3 0 2 4 = 0 ∧ bd2 9 1 3 2 = 0 := by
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
