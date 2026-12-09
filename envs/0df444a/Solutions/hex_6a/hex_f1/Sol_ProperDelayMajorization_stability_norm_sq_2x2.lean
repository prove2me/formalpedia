-- Prove2me | solution 1 for ProperDelayMajorization.stability_norm_sq_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:20:56.910595+00:00
-- url     : https://prove2.me/submissions/8723decc-534d-4c15-a075-9b992b535da7

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (a c s : Int) :
    (a + s - 2 * s) * (a + s - 2 * s) + (s + c - 2 * s) * (s + c - 2 * s) =
    (a - s) * (a - s) + (c - s) * (c - s) := by
  have h1 : a + s - 2 * s = a - s := by omega
  have h2 : s + c - 2 * s = c - s := by omega
  rw [h1, h2]
