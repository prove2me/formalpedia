-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.galois_cb_no_points_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:03:19.977891+00:00
-- url     : https://prove2.me/submissions/24f8f16d-34dd-484b-b70d-d987267e5270

import Mathlib
import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (x : Int) :
    (649 * x^2 - 1920 * x + 648) * (9 * x^4 - 12 * x^3 - 66 * x^2 + 44 * x + 113) +
    (-5841 * x^3 + 13386 * x^2 + 23211 * x - 55079) * (x^3 - 2 * x^2 - 3 * x + 1) = 18145 ∧
    (18145 : Int) ≠ 0 := by
  refine ⟨by ring, by norm_num⟩
