-- Prove2me | solution 2 for IndepPolyCollapseCore.t34_t35_t36_tail_failures
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:13.658211+00:00
-- url     : https://prove2.me/submissions/14292f92-3c59-4afd-99d2-f4491b8f67f7

import Mathlib
import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore
theorem solution :
    coeffAt (polyTkm 3 4) 15 = 1 ∧
    coeffAt (polyTkm 3 4) 14 = 60 ∧
    coeffAt (polyTkm 3 4) 13 = 5410 ∧
    isLogConcave (polyTkm 3 4) = false ∧
    isLogConcave (polyTkm 3 5) = false ∧
    isLogConcave (polyTkm 3 6) = false ∧
    isLogConcave (polyTkm 4 4) = false ∧
    isLogConcave (polyTkm 5 4) = false := by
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
