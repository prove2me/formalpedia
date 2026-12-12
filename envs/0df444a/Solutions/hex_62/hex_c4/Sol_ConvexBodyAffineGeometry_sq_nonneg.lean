-- Prove2me | solution 1 for ConvexBodyAffineGeometry.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:43:39.64442+00:00
-- url     : https://prove2.me/submissions/604af6be-1408-4e23-8b5a-156baf458f4c

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution (x : Int) : 0 ≤ x ^ 2 := by
  rcases Int.le_total 0 x with h | h
  · have : x ^ 2 = x * x := by grind
    rw [this]; exact Int.mul_nonneg h h
  · have : x ^ 2 = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)
