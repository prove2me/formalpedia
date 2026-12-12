-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:29:26.48093+00:00
-- url     : https://prove2.me/submissions/d8b134fe-b7f2-4ca4-8104-633dba7cf465

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    omega
