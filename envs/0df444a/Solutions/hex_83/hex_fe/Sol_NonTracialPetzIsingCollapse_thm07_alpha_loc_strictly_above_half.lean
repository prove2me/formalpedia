-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm07_alpha_loc_strictly_above_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:56:45.672815+00:00
-- url     : https://prove2.me/submissions/0dc53558-0a36-433f-afa5-6da10ee0353f

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX
import Theorems.hex_56.hex_3a.Thm_NonTracialPetzIsingCollapse_thm01_sld_minus_harmonic_exact_square

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) (ha : a > 0) (had : a < d) :
    (2 * a - d) * (2 * a - d) < d * d := by
  have hprod : 4 * a * (d - a) > 0 := Int.mul_pos (by omega) (by omega)
  have heq : d * d - 4 * a * (d - a) = (2 * a - d) * (2 * a - d) := thm01_sld_minus_harmonic_exact_square a d
  omega
