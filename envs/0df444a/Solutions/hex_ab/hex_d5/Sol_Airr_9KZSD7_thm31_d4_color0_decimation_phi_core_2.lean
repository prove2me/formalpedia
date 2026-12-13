-- Prove2me | solution 2 for Airr_9KZSD7.thm31_d4_color0_decimation_phi_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.206545+00:00
-- url     : https://prove2.me/submissions/aeefe97b-f36b-4a7e-85bf-6d7ecc024a98

import Mathlib
import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7
theorem solution :
    Nat.beq (3 * 8) 24 = true ∧
    Nat.beq (8 * 14) 112 = true ∧
    Nat.beq (8 + 112) 120 = true ∧
    Nat.beq (8 * 8) 64 = true ∧
    Nat.beq (3 - 2) 1 = true ∧
    Nat.beq (8 * 24) 192 = true ∧
    Nat.beq (192 * 8) 1536 = true := by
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
