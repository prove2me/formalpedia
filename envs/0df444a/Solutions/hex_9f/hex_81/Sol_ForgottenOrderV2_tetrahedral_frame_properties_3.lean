-- Prove2me | solution 3 for ForgottenOrderV2.tetrahedral_frame_properties
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:56.250769+00:00
-- url     : https://prove2.me/submissions/bdc2aa84-9b98-40e8-a918-672309ab8439

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution :
    addVec (addVec (tetVec 0) (tetVec 1)) (addVec (tetVec 2) (tetVec 3)) = ⟨0, 0, 0⟩ ∧
    dot (tetVec 0) (tetVec 0) = 3 ∧
    dot (tetVec 0) (tetVec 1) = -1 ∧
    (∀ r c : Fin 3,
      outerEntry (tetVec 0) (tetVec 0) r c + outerEntry (tetVec 1) (tetVec 1) r c +
      outerEntry (tetVec 2) (tetVec 2) r c + outerEntry (tetVec 3) (tetVec 3) r c =
      if r = c then 4 else 0) := by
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
