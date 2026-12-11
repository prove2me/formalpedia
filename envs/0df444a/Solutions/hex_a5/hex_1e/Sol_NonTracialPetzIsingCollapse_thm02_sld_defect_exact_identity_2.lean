-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm02_sld_defect_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:55:38.254666+00:00
-- url     : https://prove2.me/submissions/0b5b31e4-1ad8-4d4c-8605-edce4570c937

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) :
    (d * d - 4 * a * (d - a)) * (d * d - 4 * a * (d - a))
      = (2 * a - d) * (2 * a - d) * ((2 * a - d) * (2 * a - d)) := by
  grind
