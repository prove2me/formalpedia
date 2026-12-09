-- Prove2me | solution 1 for PolyReconfigCore.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:19:25.950809+00:00
-- url     : https://prove2.me/submissions/1be5e682-6fe9-4055-93e7-c03a6ab86ad3

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem solution (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -z := by omega
    have h3 := Int.mul_nonneg h2 h2
    rw [Int.neg_mul_neg] at h3
    exact h3
