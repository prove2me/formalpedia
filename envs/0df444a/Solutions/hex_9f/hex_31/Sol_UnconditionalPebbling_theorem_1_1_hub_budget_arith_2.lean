-- Prove2me | solution 2 for UnconditionalPebbling.theorem_1_1_hub_budget_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:36.509487+00:00
-- url     : https://prove2.me/submissions/b728620b-cfab-4115-874b-334da1a96749

import Mathlib
import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling
theorem solution (m r c0 c_h' tot s_rem : Nat)
    (htot : m + 2 ≤ tot) (hgap : s_rem + 2 * r ≤ m)
    (hacc : 2 * c_h' = tot + c0 - s_rem) :
    r + 1 ≤ c_h' := by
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
