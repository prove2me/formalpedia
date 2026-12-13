-- Prove2me | solution 2 for HybridK4BurgersCerts.cert_thm2_hybrid_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.696381+00:00
-- url     : https://prove2.me/submissions/b8af0eab-cb79-4f34-9f04-8224608a8f15

import Mathlib
import Definitions.hex_5f.hex_f2.Def_HybridK4BurgersCerts_8GDBJH

open HybridK4BurgersCerts
theorem solution :
    (2 * 1 * 5 == 10)
    && (3 * 2 * 6 == 36)
    && (4 * 3 * 7 == 84)
    && (5 * 4 * 8 == 160)
    && Nat.blt 36 125
    && Nat.blt 7 70
    && checkAllNat 20 (fun i =>
      let N := i + 6
      Nat.blt (6 * 14) ((N - 2) * (N - 3) * (N + 1) + 1)) = true := by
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
