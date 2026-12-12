-- Prove2me | solution 1 for FiniteFreeRootGaps.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:13:16.671836+00:00
-- url     : https://prove2.me/submissions/a6b3d329-e487-4101-adf8-0cfccb18c3d7

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    simpa [Int.neg_mul_neg] using h
