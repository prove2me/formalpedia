-- Prove2me | solution 1 for OpenAISunflowersSharpExt.sumShiftSq_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:07:11.096069+00:00
-- url     : https://prove2.me/submissions/bebd6b57-decf-4c35-8900-be906601d3f5

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_26.hex_eb.Thm_OpenAISunflowersSharpExt_sq_eq_zero_int
import Theorems.hex_91.hex_9e.Thm_OpenAISunflowersSharpExt_sq_nonneg_int
import Theorems.hex_f2.hex_d6.Thm_OpenAISunflowersSharpExt_sumShiftSq_nonneg

open OpenAISunflowersSharpExt

theorem solution (u : Int) (xs : List Int) :
    sumShiftSqInt u xs = 0 ↔ ∀ x ∈ xs, x = u := by
  induction xs with
  | nil =>
    constructor
    · intro _ x hx; cases hx
    · intro _; rfl
  | cons a as ih =>
    constructor
    · intro h x hx
      change (a - u) * (a - u) + sumShiftSqInt u as = 0 at h
      have h1 : 0 ≤ (a - u) * (a - u) := sq_nonneg_int (a - u)
      have h2 : 0 ≤ sumShiftSqInt u as := sumShiftSq_nonneg u as
      have ha0 : (a - u) * (a - u) = 0 := by omega
      have has0 : sumShiftSqInt u as = 0 := by omega
      have ha : a = u := by
        have := sq_eq_zero_int (a - u) ha0
        omega
      cases hx with
      | head => exact ha
      | tail _ hmem => exact (ih.mp has0) x hmem
    · intro hall
      change (a - u) * (a - u) + sumShiftSqInt u as = 0
      have ha : a = u := hall a (List.Mem.head as)
      have has : sumShiftSqInt u as = 0 := ih.mpr (fun x hx => hall x (List.Mem.tail a hx))
      rw [ha, has, Int.sub_self]; rfl
