-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm03_sld_collapse_denominator_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:55:49.629645+00:00
-- url     : https://prove2.me/submissions/aefc347f-9efe-41c4-80e1-b188d7f03f8c

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) :
    (4 * a * a - d * d) * (d * d - 4 * (d - a) * (d - a))
      = (4 * d * d - (2 * a - d) * (2 * a - d)) * ((2 * a - d) * (2 * a - d)) := by
  grind
