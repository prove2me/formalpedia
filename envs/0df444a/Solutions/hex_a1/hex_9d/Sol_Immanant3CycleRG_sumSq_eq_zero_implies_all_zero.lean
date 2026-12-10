-- Prove2me | solution 1 for Immanant3CycleRG.sumSq_eq_zero_implies_all_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:58:56.078839+00:00
-- url     : https://prove2.me/submissions/6aa46d9c-c071-42d3-87a8-90e2f3b19596

import Mathlib
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem sumSq_nn (xs : List Int) : 0 ≤ sumSq xs := by
  induction xs with
  | nil => simp [sumSq]
  | cons x xs ih => simp only [sumSq]; nlinarith [mul_self_nonneg x]

theorem solution (xs : List Int) (h : sumSq xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [sumSq] at h
    have h1 := sumSq_nn ys
    have h2 : y * y = 0 := by nlinarith [mul_self_nonneg y]
    have h3 : sumSq ys = 0 := by nlinarith [mul_self_nonneg y]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mul_self_eq_zero.mp h2
    · exact ih h3 x hx
