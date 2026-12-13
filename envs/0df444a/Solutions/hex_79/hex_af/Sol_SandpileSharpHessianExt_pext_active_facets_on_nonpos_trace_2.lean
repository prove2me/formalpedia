-- Prove2me | solution 2 for SandpileSharpHessianExt.pext_active_facets_on_nonpos_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:01.009399+00:00
-- url     : https://prove2.me/submissions/cbc2196a-252a-4497-bf1a-75ff18e24caf

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt
theorem solution
    (S α β γ : Int)
    (h_tr : α + γ ≤ 0)
    (h_ext_minus : -S < 3 * α + γ - 2 * β)
    (h_ext_plus : -3 * S ≤ 3 * α + γ + 2 * β) :
    (-S < α) ∧ (2 * α ≤ -S → -S < 2 * γ) := by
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
