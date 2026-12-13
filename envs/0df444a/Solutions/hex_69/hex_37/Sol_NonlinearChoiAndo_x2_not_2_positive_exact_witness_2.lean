-- Prove2me | solution 2 for NonlinearChoiAndo.x2_not_2_positive_exact_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:55.441535+00:00
-- url     : https://prove2.me/submissions/5e4520af-ac23-449e-85c6-2af6d2a04b98

import Mathlib
import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo
theorem solution :
    let V1 : Mat2 := ⟨1, 0, 0, 3⟩
    let V2 : Mat2 := ⟨0, 1, 3, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    let A2 := Mat2.sq A
    let B2 := Mat2.sq B
    let C2 := Mat2.sq C
    A = ⟨1, 0, 0, 9⟩ ∧ B = ⟨0, 3, 3, 0⟩ ∧ C = ⟨1, 0, 0, 9⟩ ∧
    A2.a + C2.a - 2 * B2.a = -16 ∧
    A2.a + C2.a - 2 * B2.a < 0 := by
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
