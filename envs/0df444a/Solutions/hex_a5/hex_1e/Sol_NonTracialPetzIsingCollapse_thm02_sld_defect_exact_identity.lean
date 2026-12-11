-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm02_sld_defect_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:54:55.334408+00:00
-- url     : https://prove2.me/submissions/0d94775d-126c-4551-906c-dc6c0c6ed458

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) :
    (d * d - 4 * a * (d - a)) * (d * d - 4 * a * (d - a))
      = (2 * a - d) * (2 * a - d) * ((2 * a - d) * (2 * a - d)) := by ring
