-- Prove2me | solution 2 for HypergraphSreChasm.n5_hodge_orbit_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:08.908825+00:00
-- url     : https://prove2.me/submissions/276dbf72-7533-4f50-b63c-4af226db3a00

import Mathlib
import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm
theorem solution :
    (1 + 155 + 868 : Nat) = 1024 ∧
    (1 * 1024 + 155 * 352 + 868 * 184 : Nat) = 215296 ∧
    215296 * 4096 = 1024 * 1024 * 841 ∧
    (47 * 128 : Nat) < 23 * 512 ∧
    23 * 4 = 92 := by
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
