-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm01_sld_minus_harmonic_exact_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:55:26.918382+00:00
-- url     : https://prove2.me/submissions/baa90243-1c1e-4aef-9961-543a8afdddf3

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) :
    d * d - 4 * a * (d - a) = (2 * a - d) * (2 * a - d) := by
  grind
