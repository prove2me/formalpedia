-- Prove2me | solution 1 for Sublemma.MO.mo_372469
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:58.796594+00:00
-- url     : https://prove2.me/submissions/a1adb84a-1e62-43d4-983c-c9f72a9f9b00

import Mathlib

set_option autoImplicit false

open scoped InnerProductSpace

theorem solution : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) (hv : v ≠ 0),
    Real.arccos (⟪v, v⟫_ℝ / (‖v‖ * ‖v‖)) = 0 ∧
    Real.arccos (⟪v, -v⟫_ℝ / (‖v‖ * ‖-v‖)) = Real.pi := by
  intro E _ _ v hv
  have hn : ‖v‖ * ‖v‖ ≠ 0 := by positivity
  rw [inner_neg_right, norm_neg, real_inner_self_eq_norm_mul_norm, neg_div, div_self hn]
  simp
