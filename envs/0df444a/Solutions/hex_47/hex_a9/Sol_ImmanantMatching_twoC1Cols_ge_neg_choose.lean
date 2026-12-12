-- Prove2me | solution 1 for ImmanantMatching.twoC1Cols_ge_neg_choose
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:57:07.67614+00:00
-- url     : https://prove2.me/submissions/06225bd6-d974-48a7-9376-d25e34520478

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_f3.hex_f7.Thm_ImmanantMatching_twoC1Cols_shift

open ImmanantMatching

theorem solution (cols : List Nat) :
    twoC1Cols 0 cols ≥ -((sumCols cols : Int) * ((sumCols cols : Int) - 1)) := by
  induction cols with
  | nil => simp [twoC1Cols, sumCols]
  | cons c rest ih =>
    have hsh := twoC1Cols_shift 0 1 rest
    simp only [Nat.zero_add] at hsh
    simp only [twoC1Cols, sumCols, Nat.zero_add, hsh]
    have hnonneg : 2 * (sumCols rest : Int) * ((c : Int) + 1) ≥ 0 := by
      have h1 : (sumCols rest : Int) ≥ 0 := Int.natCast_nonneg _
      have h2 : (c : Int) + 1 ≥ 0 := by omega
      exact Int.mul_nonneg (Int.mul_nonneg (by decide) h1) h2
    grind
