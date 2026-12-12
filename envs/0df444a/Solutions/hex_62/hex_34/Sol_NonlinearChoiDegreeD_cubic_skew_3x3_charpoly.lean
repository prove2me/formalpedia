-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_skew_3x3_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:18:15.50405+00:00
-- url     : https://prove2.me/submissions/bb438f6b-d6af-4bca-9b11-9782ac215e19

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (n lam : Int) :
    let a := lam + 2
    let b := -(n - 1)
    a * (a * a - b * b) - b * (a * b - b * b) + b * (b * b - a * b) =
      (lam - 2 * (n - 2)) * (lam + (n + 1)) * (lam + (n + 1)) := by
  grind
