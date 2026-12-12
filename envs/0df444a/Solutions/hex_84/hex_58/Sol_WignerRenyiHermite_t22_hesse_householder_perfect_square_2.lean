-- Prove2me | solution 2 for WignerRenyiHermite.t22_hesse_householder_perfect_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:29:43.11898+00:00
-- url     : https://prove2.me/submissions/ffc16338-bd45-469d-9005-c0cedc96ec9f

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (c : Int) :
    4 * (48 + 16 * c + 8 * (2 * c ^ 2 - 1)) = 16 * (2 * c + 1) ^ 2 + 144 := by
  apply poly_close c 0 0 0
    (.mul (.const 4) (.add (.add (.const 48) (.mul (.const 16) (.var 0))) (.mul (.const 8) (.sub (.mul (.const 2) (.pow (.var 0) 2)) (.const 1)))))
    (.add (.mul (.const 16) (.pow (.add (.mul (.const 2) (.var 0)) (.const 1)) 2)) (.const 144)) <;> rfl
