-- Prove2me | solution 3 for FermionicKyFanMultigraph.r3_k51_exact_nine_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:01.85234+00:00
-- url     : https://prove2.me/submissions/5ca8da5e-1dfe-4aa0-ad44-9276660ad3e6

import Mathlib
import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph
theorem solution :
    (3 * 2 - 1) * (3 * 2 - 1) + 8 * 2 * 3 * 3 = 13 * 13 ∧ 2 * (5 + 13) = 4 * 9 := by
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
