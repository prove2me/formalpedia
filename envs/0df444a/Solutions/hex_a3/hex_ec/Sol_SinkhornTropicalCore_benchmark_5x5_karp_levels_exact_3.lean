-- Prove2me | solution 3 for SinkhornTropicalCore.benchmark_5x5_karp_levels_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.163585+00:00
-- url     : https://prove2.me/submissions/061b233a-9567-462b-94f6-e96d5f386476

import Mathlib
import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore
theorem solution :
    let m1 : Int := 3 -- 2 * (3/2)
    let m2 : Int := 5 -- 2 * (5/2)
    let m3 : Int := 8 -- 2 * 4
    let mult1 : Int := 2
    let mult2 : Int := 1
    let mult3 : Int := 1
    0 < m1 ∧ m1 < m2 ∧ m2 < m3 ∧ mult1 + mult2 + mult3 = 5 - 1 := by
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
