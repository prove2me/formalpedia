-- Prove2me | solution 1 for CurvedGaugeTricklingDown.nonuniform_pi_over_2_exact_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:10:01.243469+00:00
-- url     : https://prove2.me/submissions/36e2db17-ac84-417f-9e30-760812caca2c

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D lam : Int) :
    (D * lam) * (D * lam) - 4 * lam * lam * (D * D - lam * lam)
      = lam * lam * (4 * lam * lam - 3 * D * D) := by
  grind
