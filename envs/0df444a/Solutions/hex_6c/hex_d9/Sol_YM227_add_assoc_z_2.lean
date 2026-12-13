-- Prove2me | solution 2 for YM227.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:38:42.232983+00:00
-- url     : https://prove2.me/submissions/9b88e98f-b669-4920-8108-fc32cf6fcee8

import Mathlib
import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227
theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c) := by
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
