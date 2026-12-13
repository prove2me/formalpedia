-- Prove2me | solution 2 for VpVnpSeparationCore.perm3_ne_det3_over_Z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:30.885914+00:00
-- url     : https://prove2.me/submissions/a6a86c01-f3f4-4dfc-ad19-9156c93b189b

import Mathlib
import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore
theorem solution :
    let J3 : Mat3 := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩
    perm3 J3 = 6 ∧ det3 J3 = 0 ∧ perm3 J3 ≠ det3 J3 := by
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
