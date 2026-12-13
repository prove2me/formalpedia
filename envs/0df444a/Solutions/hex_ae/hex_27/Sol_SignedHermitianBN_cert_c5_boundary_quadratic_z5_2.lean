-- Prove2me | solution 2 for SignedHermitianBN.cert_c5_boundary_quadratic_z5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.103694+00:00
-- url     : https://prove2.me/submissions/ecc64e10-c204-4a05-be16-fdae55873449

import Mathlib
import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5
theorem solution :
    let A : Z5 := ⟨-2, 1⟩
    let two_t0 : Z5 := ⟨3, -1⟩
    let s5m1 : Z5 := ⟨-1, 1⟩
    let c0 : Z5 := ⟨16, -7⟩
    (A * A - Z5.scale 2 (s5m1 * A) + c0 = ⟨11, -5⟩) ∧
    (two_t0 * two_t0 - Z5.scale 4 (s5m1 * two_t0) + Z5.scale 4 c0 = ⟨110, -50⟩) ∧
    ((11 : Int) * 11 < 5 * 5 * 5) := by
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
