-- Prove2me | solution 2 for DegenerateFlexibleColoring.T06_s_rank_greedy_color_remains
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:55.065012+00:00
-- url     : https://prove2.me/submissions/fbc7c870-50f4-4e43-8915-3650973a8250

import Mathlib
import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring
theorem solution (d s back_forb fwd_forb : Nat)
    (hb : back_forb ≤ d) (hf : fwd_forb ≤ s) :
    1 ≤ (d + 1 + s) - back_forb - fwd_forb := by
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
