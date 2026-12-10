-- Prove2me | solution 2 for ProjectiveCayleyBacharachRicci.galois_cb_no_points_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:03:21.044195+00:00
-- url     : https://prove2.me/submissions/d1c45747-39bb-470e-9083-6c4bda0a75e7

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (x : Int) :
    (649 * x^2 - 1920 * x + 648) * (9 * x^4 - 12 * x^3 - 66 * x^2 + 44 * x + 113) +
    (-5841 * x^3 + 13386 * x^2 + 23211 * x - 55079) * (x^3 - 2 * x^2 - 3 * x + 1) = 18145 ∧
    (18145 : Int) ≠ 0 := by
  constructor
  · grind
  · decide
