-- Prove2me | solution 2 for WignerRenyiHermite.t27_parabola_strict_convexity_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:31:07.301837+00:00
-- url     : https://prove2.me/submissions/e76fdb4c-c40a-4ab3-99ac-58e345824c05

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N u v : Int) :
    2 * ((N - 1) * u ^ 2 + (1 - u) ^ 2 + (N - 1) * v ^ 2 + (1 - v) ^ 2)
    - ((N - 1) * (u + v) ^ 2 + (2 - u - v) ^ 2)
    = N * (u - v) ^ 2 := by
  apply poly_close N u v 0
    (.sub
      (.mul (.const 2) (.add (.add (.add (.mul (.sub (.var 0) (.const 1)) (.pow (.var 1) 2)) (.pow (.sub (.const 1) (.var 1)) 2))
                                   (.mul (.sub (.var 0) (.const 1)) (.pow (.var 2) 2)))
                             (.pow (.sub (.const 1) (.var 2)) 2)))
      (.add (.mul (.sub (.var 0) (.const 1)) (.pow (.add (.var 1) (.var 2)) 2))
            (.pow (.sub (.sub (.const 2) (.var 1)) (.var 2)) 2)))
    (.mul (.var 0) (.pow (.sub (.var 1) (.var 2)) 2)) <;> rfl
