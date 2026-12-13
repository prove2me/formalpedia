-- Prove2me | solution 2 for Conway99Terwilliger.triangle_t555_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.876528+00:00
-- url     : https://prove2.me/submissions/0b8bc844-973a-4188-b817-08d631f6a2ff

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution
    (T255 T444 T445 T455 T555 E1 E2 E4 : Nat)
    (h_tot : T255 + T444 + T445 + T455 + T555 = 140)
    (h_255 : T255 = E2)
    (h_e4  : 3 * T444 + 2 * T445 + T455 = E4)
    (h_sum : E4 + E1 + 2 * E2 = 84) :
    T555 = 56 + E1 + T255 + 2 * T444 + T445 ∧ T555 ≥ 56 + E1 + E2 := by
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
