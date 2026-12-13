-- Prove2me | solution 3 for ValiantHierarchyCore.dyadic_placement_subdivision
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:23.009698+00:00
-- url     : https://prove2.me/submissions/dd7cff99-99f1-4c02-a9bc-0e76451db763

import Mathlib
import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore
theorem solution (k j : Nat) (hj : j < 2 ^ k) :
    2 * j < 2 ^ (k + 1) ∧ 2 * j + 1 < 2 ^ (k + 1) ∧ 2 * j ≠ 2 * j + 1 := by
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
