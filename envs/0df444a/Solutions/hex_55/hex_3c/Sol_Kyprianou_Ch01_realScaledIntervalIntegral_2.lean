-- Prove2me | solution 2 for Kyprianou.Ch01.realScaledIntervalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:35.442638+00:00
-- url     : https://prove2.me/submissions/4f505b6b-4479-4214-9565-63304132146d

import Mathlib
open MeasureTheory intervalIntegral
set_option autoImplicit false
theorem solution (c t : ℝ) (f : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..t, c * f (c * s)) =
      (∫ a in (0 : ℝ)..c * t, f a) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
