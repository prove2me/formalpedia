-- Prove2me | solution 2 for ImmanantMatching.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:53:11.217878+00:00
-- url     : https://prove2.me/submissions/769898f3-3166-47a3-8644-72268ad702e7

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (x : Int) : x ^ 2 ≥ 0 := by
  have hpow : x ^ 2 = x * x := by grind
  rw [hpow]
  by_cases hx : x ≥ 0
  · exact Int.mul_nonneg hx hx
  · have hneg : -x ≥ 0 := by omega
    have hprod : (-x) * (-x) ≥ 0 := Int.mul_nonneg hneg hneg
    grind
