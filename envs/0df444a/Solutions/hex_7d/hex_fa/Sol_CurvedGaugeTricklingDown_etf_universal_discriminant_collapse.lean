-- Prove2me | solution 1 for CurvedGaugeTricklingDown.etf_universal_discriminant_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:08:15.389324+00:00
-- url     : https://prove2.me/submissions/779d4913-ca75-4793-b09e-8c165a14e4c5

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (n rho1 rho2 : Int)
    (hprod : rho1 * rho2 = -(n - 1)) :
    let d := n - 2
    let k := d - rho1 - rho2
    (d - 2 * rho1) * (d - 2 * rho1) + 4 * rho1 * k = n * n ∧
    (d - 2 * rho2) * (d - 2 * rho2) + 4 * rho2 * k = n * n := by
  have h1 : 4 * rho1 * rho2 = -4 * (n - 1) := by grind
  constructor <;> grind
