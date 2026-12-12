-- Prove2me | solution 1 for MatroidHStarCore.sumRange_triangle_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:36:08.521522+00:00
-- url     : https://prove2.me/submissions/6dc0e063-6f72-4a01-a006-3b7293888382

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem sumRange_eq' (m : Nat) (f : Nat → Int) : sumRange m f = ∑ x ∈ Finset.range m, f x := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih, Finset.sum_range_succ]

theorem solution (D : Nat) (F : Nat → Nat → Int) :
    sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r => F i (i + r))) =
    sumRange (D + 1) (fun j => sumRange (j + 1) (fun i => F i j)) := by
  simp only [sumRange_eq']
  have h : ∀ i, ∑ r ∈ Finset.range (D + 1 - i), F i (i + r) = ∑ j ∈ Finset.Ico i (D + 1), F i j := by
    intro i
    rw [Finset.sum_Ico_eq_sum_range]
  simp only [h]
  apply Finset.sum_comm'
  intro i j
  simp only [Finset.mem_range, Finset.mem_Ico]
  omega
