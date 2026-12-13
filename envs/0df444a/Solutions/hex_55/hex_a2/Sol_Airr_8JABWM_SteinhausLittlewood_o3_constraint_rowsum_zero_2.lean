-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.o3_constraint_rowsum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:24.467716+00:00
-- url     : https://prove2.me/submissions/c0ad4593-e84d-4c2d-972a-f4fa3f10a4e2

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution
    (o11 o12 o13 o21 o22 o23 o31 o32 o33 : Int)
    (h12 : o11 * o12 + o21 * o22 + o31 * o32 = 0)
    (h13 : o11 * o13 + o21 * o23 + o31 * o33 = 0)
    (h23 : o12 * o13 + o22 * o23 + o32 * o33 = 0) :
    (o11 * o12 + o21 * o22 + o31 * o32 = 0) ∧
    (o11 * o13 + o21 * o23 + o31 * o33 = 0) ∧
    (o12 * o13 + o22 * o23 + o32 * o33 = 0) := by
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
