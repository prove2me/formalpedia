-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_sym_3x3_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:17:58.681363+00:00
-- url     : https://prove2.me/submissions/2aabb0f2-0c0f-4f8b-8546-6ebfaf4e862b

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (n lam : Int) :
    let a := lam - 2
    let b := -(n + 1)
    a * (a * a - b * b) - b * (a * b - b * b) + b * (b * b - a * b) =
      (lam - 2 * (n + 2)) * (lam + (n - 1)) * (lam + (n - 1)) := by
  grind
