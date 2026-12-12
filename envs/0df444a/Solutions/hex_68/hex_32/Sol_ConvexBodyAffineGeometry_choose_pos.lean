-- Prove2me | solution 1 for ConvexBodyAffineGeometry.choose_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:48:47.629292+00:00
-- url     : https://prove2.me/submissions/7881b6e8-ada5-4194-92b8-8b84a50070d6

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym

open ConvexBodyAffineGeometry

theorem solution : ∀ N r, r ≤ N → 0 < choose N r
  | 0, r, hr => by
    have h0 : r = 0 := by omega
    rw [h0]; decide
  | N + 1, 0, _ => by
    rw [binom_pascal_sym.1 (N + 1)]; omega
  | N + 1, r' + 1, hr => by
    simp only [choose]
    have h1 := solution N r' (by omega)
    omega
