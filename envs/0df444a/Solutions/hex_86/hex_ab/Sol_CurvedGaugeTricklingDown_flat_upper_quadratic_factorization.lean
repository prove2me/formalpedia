-- Prove2me | solution 1 for CurvedGaugeTricklingDown.flat_upper_quadratic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:05:49.89992+00:00
-- url     : https://prove2.me/submissions/974bb9de-809a-43ab-9828-807914bc6a40

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D mu lam : Int) :
    (mu - D) * lam * lam + D * D * lam - D * D * mu
      = (lam - D) * ((mu - D) * lam + D * mu) := by
  grind
