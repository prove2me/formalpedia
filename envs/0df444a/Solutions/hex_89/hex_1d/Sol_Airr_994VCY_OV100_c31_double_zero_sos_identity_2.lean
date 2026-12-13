-- Prove2me | solution 2 for Airr_994VCY.OV100.c31_double_zero_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:40.780513+00:00
-- url     : https://prove2.me/submissions/fdc5a8a1-a1fe-4988-96d0-b6475c4acd04

import Mathlib
import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt
theorem solution (D12 D14 trQ2 sQs Q14 Ccross : Int)
    (hQ14 : 24 * Q14 = 24 * trQ2 - 12 * sQs + D14)
    (hCr : 3 * Ccross = 8 * D12 - 3 * sQs) :
    144 * D12 - 2 * D14 + 24 * trQ2 - 48 * sQs =
    24 * Q14 + 36 * Ccross + 3 * (16 * D12 - D14) := by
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
