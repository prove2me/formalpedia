-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.post_splice_compensated_test_difference_is_shifted_copy_difference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:57:06.561827+00:00
-- url     : https://prove2.me/submissions/f19cf3b4-2dd6-4217-b00b-c7fb8632f254

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem solution (H D : ℝ → ℝ) (ψ a b l : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hl : l < a)
    (hH : IntervalIntegrable H volume 0 a)
    (hH' : IntervalIntegrable H volume a b)
    (he : ∀ t > l, H t = D (t-l)) :
    (H b - ψ * (∫ t in (0:ℝ)..b,H t)) -
      (H a - ψ * (∫ t in (0:ℝ)..a,H t)) =
      D (b-l) - D (a-l) - ψ * (∫ t in a-l..b-l,D t) := by
  have heI : (∫ t in a..b,H t) = ∫ t in a-l..b-l,D t := by
    calc
      _ = ∫ t in a..b,D (t-l) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        exact he t (hl.trans_le ht.1)
      _ = _ := intervalIntegral.integral_comp_sub_right D l
  rw [← intervalIntegral.integral_add_adjacent_intervals hH hH',heI,he a hl,he b (hl.trans_le hab)]
  ring
