-- Prove2me | solution 2 for NonlinearChoiDegreeD.witt_isotropic_nonattainment_rank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:43.48284+00:00
-- url     : https://prove2.me/submissions/e7314473-92f1-497e-bb99-a8131376d3c8

import Mathlib
import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD
theorem solution (n k s dU : Nat)
    (hn : n ≥ 1)
    (hk : k ≤ 2 * n - 1)
    (hs : s ≤ k)
    (hwitt : 2 * dU ≤ s) :
    dU < n := by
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
