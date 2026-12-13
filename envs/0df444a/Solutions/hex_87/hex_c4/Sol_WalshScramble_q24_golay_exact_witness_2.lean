-- Prove2me | solution 2 for WalshScramble.q24_golay_exact_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.107483+00:00
-- url     : https://prove2.me/submissions/db04cb98-fa86-4aaf-982a-2c446aa3006b

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble
theorem solution :
    let ballSz := binom 24 0 + binom 24 1 + binom 24 2 + binom 24 3
    let ballBd := 21 * binom 24 3
    let cov := 4096 * ballSz
    let sSz := 2 ^ 24 - cov
    ballSz = 2325 ∧ ballBd = 42504 ∧ sSz = 7254016 ∧ sSz * 2048 = 1771 * 2 ^ 23 ∧
    ballBd < sSz ∧ sSz < 2 ^ 23 := by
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
