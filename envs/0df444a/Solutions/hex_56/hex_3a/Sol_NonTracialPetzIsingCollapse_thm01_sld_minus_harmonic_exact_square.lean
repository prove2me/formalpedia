-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm01_sld_minus_harmonic_exact_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:52:12.939873+00:00
-- url     : https://prove2.me/submissions/dcff83b6-e3ea-435b-91c7-c12e7a0d031a

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) :
    d * d - 4 * a * (d - a) = (2 * a - d) * (2 * a - d) := by ring
