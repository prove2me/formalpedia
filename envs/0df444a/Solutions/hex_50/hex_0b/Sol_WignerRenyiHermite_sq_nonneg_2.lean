-- Prove2me | solution 2 for WignerRenyiHermite.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:28:41.967982+00:00
-- url     : https://prove2.me/submissions/db7c6001-1773-46f2-9df9-582faf557f00

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg h' h'
