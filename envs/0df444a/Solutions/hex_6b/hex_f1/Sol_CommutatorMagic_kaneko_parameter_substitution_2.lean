-- Prove2me | solution 2 for CommutatorMagic.kaneko_parameter_substitution
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:52.463356+00:00
-- url     : https://prove2.me/submissions/de8800be-fe99-435f-8f19-241ce6608885

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution (m r s j : Int) :
    let k := r - j - 1
    let c := s - r + 1
    let sp := m - 2 * r + 2
    k + 1 = r - j ∧
    k + c = s - j ∧
    k + sp - c = m - s - j ∧
    k + sp - 1 = m - r - j ∧
    2 * k + sp = m - 2 * j ∧
    2 * k + sp - 1 = m - 2 * j - 1 := by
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
