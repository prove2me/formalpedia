-- Prove2me | solution 2 for QuantumFrustration.thm2_hadamard_mod4_triangle_free
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:58.50543+00:00
-- url     : https://prove2.me/submissions/c5b72830-84c7-4228-9b01-d611cda20155

import Mathlib
import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8
theorem solution (k a b c d : Int)
    (h12 : (a + b) - (c + d) = 0)
    (h13 : (a + c) - (b + d) = 0)
    (h23 : (a + d) - (b + c) = 0)
    (htot : a + b + c + d = 4 * k + 2) : False := by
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
