-- Prove2me | solution 1 for DelsarteBesselKyFan.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:18:50.448566+00:00
-- url     : https://prove2.me/submissions/a5fdb9b6-952b-45c7-a972-719db19e0203

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH

open DelsarteBesselKyFan

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg
