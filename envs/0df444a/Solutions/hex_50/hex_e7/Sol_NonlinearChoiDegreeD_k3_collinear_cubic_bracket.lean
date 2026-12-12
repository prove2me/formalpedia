-- Prove2me | solution 1 for NonlinearChoiDegreeD.k3_collinear_cubic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:17:35.718012+00:00
-- url     : https://prove2.me/submissions/d1436537-496b-4101-b3f6-8bfc78d0a842

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    (16 * 1 + 8 * 4 - 64 : Int) < 0 ∧
    (16 * 8 + 8 * 4 * 7 - 343 : Int) > 0 := by
  decide
