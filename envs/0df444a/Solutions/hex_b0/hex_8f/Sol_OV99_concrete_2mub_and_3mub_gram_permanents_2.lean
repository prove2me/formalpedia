-- Prove2me | solution 2 for OV99.concrete_2mub_and_3mub_gram_permanents
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:14.161655+00:00
-- url     : https://prove2.me/submissions/9262f7b3-568e-4713-a5a5-2c842ed6ecb2

import Mathlib
import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3
theorem solution :
    permMat (gramList mub2Spinors) = ⟨12, 0⟩ ∧
    permRyser (gramList mub2Spinors) = ⟨12, 0⟩ ∧
    sumPrincipalPerms (gramList mub2Spinors) = ⟨32, 0⟩ ∧
    sumPrincipalRyser (gramList mub2Spinors) = ⟨32, 0⟩ ∧
    permRyser (gramList mub3Spinors) = ⟨240, 0⟩ ∧
    sumPrincipalRyser (gramList mub3Spinors) = ⟨864, 0⟩ := by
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
