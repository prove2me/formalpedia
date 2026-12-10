-- Prove2me | solution 1 for F140GrassmannPolarSNF.g242_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:38:10.579599+00:00
-- url     : https://prove2.me/submissions/06e83032-4590-4469-b3d3-f6cce7250de0

import Mathlib.Tactic

theorem solution :
    (13 + 2 + 6 + 13 + 1 : Int) = 35 ∧
    (13 + 2 + 6 + 13 + 1 : Int) = 35 ∧
    (21 + 13 + 1 : Int) = 35 := by
  norm_num
