-- Prove2me | solution 2 for SandpileSharpHessianExt.trace_bound_and_closed_facet_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.82281+00:00
-- url     : https://prove2.me/submissions/c3649395-18c3-42e3-a55d-e5ac94a4189a

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt
theorem solution
    (S α β γ : Int) (hS : 1 ≤ S)
    (h_diag_plus : -2 * S < α + γ + 2 * β)
    (h_diag_minus : 0 < α + γ - 2 * β) :
    (-S < α + γ) ∧
    (2 * α = -S → (-S < α) ∧ (-S < 3 * α + γ - 2 * β) ∧ (-3 * S ≤ 3 * α + γ + 2 * β)) := by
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
