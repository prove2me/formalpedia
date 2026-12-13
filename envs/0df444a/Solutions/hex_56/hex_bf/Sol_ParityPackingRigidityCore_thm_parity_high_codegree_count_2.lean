-- Prove2me | solution 2 for ParityPackingRigidityCore.thm_parity_high_codegree_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:51.733146+00:00
-- url     : https://prove2.me/submissions/dc4e21d5-f75e-4e3d-8d12-b4285b9ce857

import Mathlib
import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore
theorem solution (M q1 q3 t alpha : Nat)
    (hpart : q1 + q3 = M)
    (hsum : q1 + 3 * q3 ≤ M + t * alpha) :
    2 * q3 ≤ t * alpha := by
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
