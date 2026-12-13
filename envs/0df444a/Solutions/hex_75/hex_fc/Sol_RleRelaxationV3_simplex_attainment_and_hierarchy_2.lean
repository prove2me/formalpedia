-- Prove2me | solution 2 for RleRelaxationV3.simplex_attainment_and_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:20.829482+00:00
-- url     : https://prove2.me/submissions/976ed38f-4788-4f18-a614-7d35cef6b5a0

import Mathlib
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3
theorem solution :
    let p0 : Q := ⟨9, 34, by decide⟩
    let pr : Q := ⟨25, 102, by decide⟩
    let lam : Q := ⟨27, 25, by decide⟩
    qEq (qAdd p0 (qMul (qOfInt 3) pr)) qOne ∧
    qEq (qMul pr lam) p0 ∧
    qEq (qSub qOne p0) ⟨25, 34, by decide⟩ ∧
    qEq (qSub ⟨73, 100, by decide⟩ ⟨2, 3, by decide⟩) ⟨19, 300, by decide⟩ ∧
    qEq (qSub ⟨25, 34, by decide⟩ ⟨73, 100, by decide⟩) ⟨9, 1700, by decide⟩ ∧
    qEq (qSub ⟨25, 34, by decide⟩ ⟨2, 3, by decide⟩) ⟨7, 102, by decide⟩ ∧
    qEq (qSub ⟨3, 4, by decide⟩ ⟨25, 34, by decide⟩) ⟨1, 68, by decide⟩ := by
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
