-- Prove2me | solution 1 for RechtReComplete45.c4_log_deriv_numerator
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:58:37.772618+00:00
-- url     : https://prove2.me/submissions/51606337-d441-46bb-a651-3e316f22deef

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (n : Int) :
    3 * (3 * n - 4) * (n - 1) * (n - 2)
      + 9 * n * (n - 1) * (n - 2)
      - 4 * n * (3 * n - 4) * (n - 2)
      - 2 * n * (3 * n - 4) * (n - 1)
    = -4 * (3 * n * n - 8 * n + 6) := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
    | (unfold c4Num c4Den; grind)
    | (unfold c4Den; decide)
    | (simp only [c4Num, c4Den]; decide)
    | (simp only [f55Num, f55Den]; decide)
    | (unfold c4Den; omega)
    | (subst_vars; grind)
