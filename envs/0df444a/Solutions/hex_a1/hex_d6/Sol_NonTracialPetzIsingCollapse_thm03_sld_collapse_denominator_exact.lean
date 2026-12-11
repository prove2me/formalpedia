-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm03_sld_collapse_denominator_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:54:28.679794+00:00
-- url     : https://prove2.me/submissions/aa516610-1ce9-42c7-a64c-1b3c69a498d2

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) :
    (4 * a * a - d * d) * (d * d - 4 * (d - a) * (d - a))
      = (4 * d * d - (2 * a - d) * (2 * a - d)) * ((2 * a - d) * (2 * a - d)) := by ring
