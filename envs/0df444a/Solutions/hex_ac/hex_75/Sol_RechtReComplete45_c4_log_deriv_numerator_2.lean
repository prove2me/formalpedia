-- Prove2me | solution 2 for RechtReComplete45.c4_log_deriv_numerator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:27:18.96931+00:00
-- url     : https://prove2.me/submissions/b3e72775-facd-4455-b86f-a1e4a0f44896

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (n : Int) :
    3 * (3 * n - 4) * (n - 1) * (n - 2)
      + 9 * n * (n - 1) * (n - 2)
      - 4 * n * (3 * n - 4) * (n - 2)
      - 2 * n * (3 * n - 4) * (n - 1)
    = -4 * (3 * n * n - 8 * n + 6) := by
  grind
