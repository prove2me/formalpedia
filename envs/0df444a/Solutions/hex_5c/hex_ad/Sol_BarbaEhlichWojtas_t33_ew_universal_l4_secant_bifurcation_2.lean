-- Prove2me | solution 2 for BarbaEhlichWojtas.t33_ew_universal_l4_secant_bifurcation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:56:00.667838+00:00
-- url     : https://prove2.me/submissions/e8e560bf-a2b5-4ff6-af5e-1dfa3ca5c50d

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_d1.hex_59.Thm_BarbaEhlichWojtas_poly_close

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (m : Int) :
    (23 * m * m - 28 * m + 8) * (23 * m * m - 28 * m + 8)
      - 64 * (2 * m - 1) * (2 * m - 1) * (2 * m - 1) * (m - 1)
    = m * m * m * (17 * m - 8) := by
  apply poly_close m 0 0 0
    (.sub (.mul (.add (.sub (.mul (.mul (.const 23) (.var 0)) (.var 0)) (.mul (.const 28) (.var 0))) (.const 8))
                (.add (.sub (.mul (.mul (.const 23) (.var 0)) (.var 0)) (.mul (.const 28) (.var 0))) (.const 8)))
          (.mul (.mul (.mul (.mul (.const 64) (.sub (.mul (.const 2) (.var 0)) (.const 1)))
                            (.sub (.mul (.const 2) (.var 0)) (.const 1)))
                      (.sub (.mul (.const 2) (.var 0)) (.const 1)))
                (.sub (.var 0) (.const 1))))
    (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.sub (.mul (.const 17) (.var 0)) (.const 8))) <;> rfl
