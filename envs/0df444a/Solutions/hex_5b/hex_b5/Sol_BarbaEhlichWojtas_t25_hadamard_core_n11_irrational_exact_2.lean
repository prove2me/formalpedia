-- Prove2me | solution 2 for BarbaEhlichWojtas.t25_hadamard_core_n11_irrational_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:12.984731+00:00
-- url     : https://prove2.me/submissions/afd1320f-2ae2-4b76-b7c7-91d879a48bb9

import Mathlib
import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr
theorem solution :
    -- s=3 (N=11): ||O_11^*||_4^4 = (493 - 40 sqrt(3)) / 363
    -- (2sqrt(3)-1)^2 = 13 - 4sqrt(3) -> ^4 = 217 - 104sqrt(3) -> *15 = 3255 - 1560sqrt(3)
    -- (5+sqrt(3))^2 = 28 + 10sqrt(3) -> ^4 = 1084 + 560sqrt(3) -> *2 = 2168 + 1120sqrt(3)
    -- Sum = 5423 - 440 sqrt(3) = 11 * (493 - 40 sqrt(3)), divided by 3 * 1331 = 11 * 363!
    (15 : Int) * 217 + 2 * 1084 = 11 * 493 ∧
    (15 : Int) * (-104) + 2 * 560 = 11 * (-40) ∧
    (3 : Int) * 1331 = 11 * 363 := by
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
