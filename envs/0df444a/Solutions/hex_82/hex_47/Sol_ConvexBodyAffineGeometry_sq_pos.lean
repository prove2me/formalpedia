-- Prove2me | solution 1 for ConvexBodyAffineGeometry.sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:43:56.242134+00:00
-- url     : https://prove2.me/submissions/3031c2d6-91ed-4629-81b4-2dadbafe9055

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution {x : Int} (hx : 0 < x) : 0 < x ^ 2 := by
  have : x ^ 2 = x * x := by grind
  rw [this]; exact Int.mul_pos hx hx
