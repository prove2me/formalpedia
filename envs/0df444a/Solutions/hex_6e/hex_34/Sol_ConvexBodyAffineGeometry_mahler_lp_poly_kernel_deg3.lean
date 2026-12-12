-- Prove2me | solution 1 for ConvexBodyAffineGeometry.mahler_lp_poly_kernel_deg3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:45:59.309792+00:00
-- url     : https://prove2.me/submissions/cde3ca84-4d60-4aea-ab31-23d2ea85f512

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_82.hex_47.Thm_ConvexBodyAffineGeometry_sq_pos

open ConvexBodyAffineGeometry

theorem solution
    (d y : Int) (hd : 2 ≤ d) (hy : 0 < y) :
    (6 * d * y + 3 * (d * y) ^ 2 + (d * y) ^ 3) - d * (6 * y + 3 * y ^ 2 + y ^ 3)
      = d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) ∧
    0 < d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) := by
  have hid :
      (6 * d * y + 3 * (d * y) ^ 2 + (d * y) ^ 3) - d * (6 * y + 3 * y ^ 2 + y ^ 3)
        = d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) := by
    grind
  have h1 : 0 < d * (d - 1) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < y ^ 2 := sq_pos hy
  have h3 : 0 < (d + 1) * y := Int.mul_pos (by omega) hy
  have h4 : 0 < d * (d - 1) * y ^ 2 := Int.mul_pos h1 h2
  have h5 : 0 < d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) := Int.mul_pos h4 (by omega)
  exact ⟨hid, h5⟩
