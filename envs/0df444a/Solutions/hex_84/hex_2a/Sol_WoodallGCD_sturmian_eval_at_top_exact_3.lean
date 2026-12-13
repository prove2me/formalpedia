-- Prove2me | solution 3 for WoodallGCD.sturmian_eval_at_top_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:49.77547+00:00
-- url     : https://prove2.me/submissions/4672745b-064f-420d-9d39-29f042de5ab3

import Mathlib
import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD
theorem solution :
    1 - minFSturm 4 3 = phiZChain 4 3 ∧
    1 - minFSturm 5 2 = phiZChain 5 2 ∧
    1 - minFSturm 5 3 = phiZChain 5 3 ∧
    1 - minFSturm 6 2 = phiZChain 6 2 ∧
    1 - minFSturm 6 3 = phiZChain 6 3 ∧
    1 - minFSturm 7 2 = phiZChain 7 2 := by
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
