-- Prove2me | solution 2 for HeisenbergSU3Chasms.s2_d3_schur_sos_and_tight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:07:43.353309+00:00
-- url     : https://prove2.me/submissions/08986ba3-f4fd-44db-be6f-7831cb3fab09

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_29.hex_18.Thm_HeisenbergSU3Chasms_rat_sq_nonneg

open HeisenbergSU3Chasms

theorem solution (x1 x2 z1 z2 : Rat) :
    let Q := (3 / 2 : Rat) * (x1*x1 + x2*x2 + z1*z1 + z2*z2) - 2*x1*x2 - 2*z1*z2 +
             2*(x1 + x2)*(z1 + z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    0 ≤ Q - (-3 / 2) * N ∧
    ((3 / 2 : Rat) * 4 - 2 - 2 + 2 * 2 * (-2) = (-3 / 2) * 4) := by
  constructor
  · have hid : ((3 / 2 : Rat) * (x1*x1 + x2*x2 + z1*z1 + z2*z2) - 2*x1*x2 - 2*z1*z2 +
        2*(x1 + x2)*(z1 + z2)) - (-3 / 2) * (x1*x1 + x2*x2 + z1*z1 + z2*z2) =
        2*((x1 - x2)*(x1 - x2)) + 2*((z1 - z2)*(z1 - z2)) +
        (x1 + x2 + z1 + z2)*(x1 + x2 + z1 + z2) := by grind
    rw [hid]
    have h1 := rat_sq_nonneg (x1 - x2)
    have h2 := rat_sq_nonneg (z1 - z2)
    have h3 := rat_sq_nonneg (x1 + x2 + z1 + z2)
    grind
  · grind
