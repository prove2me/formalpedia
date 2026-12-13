-- Prove2me | solution 2 for QuantumWassersteinQEC.hamming_ball_n5_d2_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:39.068634+00:00
-- url     : https://prove2.me/submissions/174bc268-dcf2-4e8d-bc78-9f5bb7ed6e61

import Mathlib
import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt
theorem solution :
    let d5 : Nat := 2 ^ 5
    let b0 : Nat := 1
    let b1 : Nat := 1 + 5 * (2 ^ 2 - 1)
    let b2 : Nat := 1 + 5 * (2 ^ 2 - 1) + 10 * (2 ^ 2 - 1) ^ 2
    b0 = 1 ∧ b1 = 16 ∧ d5 ≤ b2 ∧ (d5 - b0) + (d5 - b1) = 47 ∧ d5 = 32 := by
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
