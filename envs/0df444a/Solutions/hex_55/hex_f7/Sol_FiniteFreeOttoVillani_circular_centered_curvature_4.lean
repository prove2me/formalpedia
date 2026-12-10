-- Prove2me | solution 1 for FiniteFreeOttoVillani.circular_centered_curvature_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:59:24.434624+00:00
-- url     : https://prove2.me/submissions/178bf4a3-c55b-40e5-88d3-f56360a75204

import Theorems.hex_8c.hex_b3.Thm_FiniteFreeOttoVillani_circular_laplacian_identity_4

open FiniteFreeOttoVillani

theorem solution (v1 v2 v3 v4 : Int) (hsum : v1 + v2 + v3 + v4 = 0) :
    (v1 - v2) * (v1 - v2) + (v1 - v3) * (v1 - v3) + (v1 - v4) * (v1 - v4)
      + (v2 - v3) * (v2 - v3) + (v2 - v4) * (v2 - v4) + (v3 - v4) * (v3 - v4)
      = 4 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) := by
  rw [circular_laplacian_identity_4, hsum]
  omega
