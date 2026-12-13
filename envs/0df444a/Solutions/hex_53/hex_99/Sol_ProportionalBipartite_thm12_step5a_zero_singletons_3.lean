-- Prove2me | solution 3 for ProportionalBipartite.thm12_step5a_zero_singletons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.31234+00:00
-- url     : https://prove2.me/submissions/ac62d2fb-4004-43c2-8b6c-9eb96b501fb3

import Mathlib
import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams
theorem solution (k a1 c_distinct : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (h_pairs : 2 * (k - a1) ≤ 2 * k - 4)
    (h_max_colors : c_distinct ≤ (k - a1) + ((2 * k - 4) - 2 * (k - a1)))
    (h_u2_need : k - 1 ≤ c_distinct) : False := by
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
