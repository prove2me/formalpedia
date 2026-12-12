-- Prove2me | solution 2 for MatroidHStarCore.sumRange_triangle_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:37:30.320066+00:00
-- url     : https://prove2.me/submissions/1bab798d-dfed-48ca-8a1d-23648eaead57

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_b3.hex_61.Thm_MatroidHStarCore_sumRange_add
import Theorems.hex_17.hex_79.Thm_MatroidHStarCore_sumRange_congr

open MatroidHStarCore

theorem solution (D : Nat) (F : Nat → Nat → Int) :
    sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r => F i (i + r))) =
    sumRange (D + 1) (fun j => sumRange (j + 1) (fun i => F i j)) := by
  induction D with
  | zero => simp [sumRange]
  | succ D ih =>
    have hlhs : sumRange (D + 2) (fun i => sumRange (D + 2 - i) (fun r => F i (i + r))) =
        sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r => F i (i + r))) +
        sumRange (D + 2) (fun i => F i (D + 1)) := by
      have h1 : sumRange (D + 2) (fun i => sumRange (D + 2 - i) (fun r => F i (i + r))) =
          sumRange (D + 1) (fun i => sumRange (D + 2 - i) (fun r => F i (i + r))) +
          F (D + 1) (D + 1) := by
        simp [sumRange]
      rw [h1]
      have h2 : sumRange (D + 1) (fun i => sumRange (D + 2 - i) (fun r => F i (i + r))) =
          sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r => F i (i + r)) + F i (D + 1)) := by
        apply sumRange_congr
        intro i hi
        have hsub : D + 2 - i = (D + 1 - i) + 1 := by omega
        rw [hsub]
        simp only [sumRange]
        have hadd : i + (D + 1 - i) = D + 1 := by omega
        rw [hadd]
      rw [h2, sumRange_add]
      simp [sumRange]
      omega
    rw [hlhs, ih]
    simp [sumRange]
