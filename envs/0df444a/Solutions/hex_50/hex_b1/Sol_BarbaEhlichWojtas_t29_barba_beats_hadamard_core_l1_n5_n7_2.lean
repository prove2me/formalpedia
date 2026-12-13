-- Prove2me | solution 2 for BarbaEhlichWojtas.t29_barba_beats_hadamard_core_l1_n5_n7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:12.922483+00:00
-- url     : https://prove2.me/submissions/0da17729-dd2d-40e9-9820-429638a2ac8a

import Mathlib
import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr
theorem solution :
    -- For odd N >= 3, Barba bound sqrt(2N-1) + (N-1)sqrt(N-1) > 1 + (N-1)sqrt(N+1)
    -- At N=5: 11 > 1 + 4 sqrt(6) <=> 10 > 4 sqrt(6) <=> 100 > 96!
    -- At N=3: sqrt(5) + 2 sqrt(2) > 5 <=> 13 + 4 sqrt(10) > 25 <=> 4 sqrt(10) > 12 <=> 160 > 144!
    (10 : Int) * 10 > 16 * 6 ∧ (16 : Int) * 10 > 12 * 12 := by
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
