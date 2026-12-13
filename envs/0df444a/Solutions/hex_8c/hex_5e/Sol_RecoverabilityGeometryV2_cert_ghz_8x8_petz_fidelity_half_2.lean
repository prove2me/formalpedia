-- Prove2me | solution 2 for RecoverabilityGeometryV2.cert_ghz_8x8_petz_fidelity_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:49.258327+00:00
-- url     : https://prove2.me/submissions/010fcc5e-5948-4933-808f-84c4abb49ac0

import Mathlib
import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2
theorem solution :
    ghzMarginalsDiagonalAndIdempotent = true ∧
    trRhoGHZ2 = 2 ∧
    trSigmaGHZ2 = 2 ∧
    trRhoSigmaGHZ4 = 2 := by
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
