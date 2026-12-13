-- Prove2me | solution 3 for ForgottenOrderV2.tetrahedral_S4_orbit_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.393661+00:00
-- url     : https://prove2.me/submissions/06759cbd-17aa-4962-ae0e-dd7bf741ee12

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution :
    let hs := allPerms4.map holonomyBloch
    allPerms4.length = 24 ∧
    allPerms4.Nodup ∧
    countVec ⟨4, 0, 0⟩ hs = 4 ∧
    countVec ⟨-4, 0, 0⟩ hs = 4 ∧
    countVec ⟨0, 4, 0⟩ hs = 4 ∧
    countVec ⟨0, -4, 0⟩ hs = 4 ∧
    countVec ⟨0, 0, 4⟩ hs = 4 ∧
    countVec ⟨0, 0, -4⟩ hs = 4 := by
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
