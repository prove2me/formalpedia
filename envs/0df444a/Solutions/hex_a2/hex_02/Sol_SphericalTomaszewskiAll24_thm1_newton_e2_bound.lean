-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_newton_e2_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:48:03.778054+00:00
-- url     : https://prove2.me/submissions/e9cd16fd-9434-499d-97a3-fdc5d41100ac

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_c9.hex_c1.Thm_SphericalTomaszewskiAll24_sum_sq_nonneg
import Theorems.hex_7d.hex_71.Thm_SphericalTomaszewskiAll24_thm1_elemSym2_identity

open SphericalTomaszewskiAll24

theorem solution (xs : List Int) :
    2 * elemSym2 xs ≤ xs.sum * xs.sum := by
  have hid := thm1_elemSym2_identity xs
  have hsq := sum_sq_nonneg xs
  omega
