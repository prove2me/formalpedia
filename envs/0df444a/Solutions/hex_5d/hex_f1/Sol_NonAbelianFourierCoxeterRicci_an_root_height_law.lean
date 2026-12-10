-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.an_root_height_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:57:55.401827+00:00
-- url     : https://prove2.me/submissions/7c66b40f-7233-4767-a2e9-55002d71bbe5

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (h : Int) (hh : 1 ≤ h) :
    3 + 2 * (h - 1) = 2 * h + 1 ∧
    3 ≤ 2 * h + 1 ∧
    (2 * h + 1 = 3 ↔ h = 1) := by
  omega
