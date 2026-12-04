-- Prove2me | solution 1 for LefebvreLemmas.geo_sum_sq_medians
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:59:35.767793+00:00
-- url     : https://prove2.me/submissions/f02600f9-60c1-4db2-b6df-4f85a7979884

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u
theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) :
    ‖a - midpoint ℝ b c‖ ^ 2 + ‖b - midpoint ℝ c a‖ ^ 2 + ‖c - midpoint ℝ a b‖ ^ 2 =
      3 / 4 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2) := by
  simp only [midpoint_eq_smul_add, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, real_inner_comm, invOf_eq_inv]
  ring
