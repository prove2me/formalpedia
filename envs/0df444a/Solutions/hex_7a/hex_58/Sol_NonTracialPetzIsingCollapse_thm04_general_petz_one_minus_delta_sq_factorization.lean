-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm04_general_petz_one_minus_delta_sq_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:54:01.915546+00:00
-- url     : https://prove2.me/submissions/876c1cea-0a7e-4c65-a890-05d805899439

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d m : Int) :
    2 * m * (2 * a - d) * (2 * a - d) - (m - 2 * a * (d - a)) * (m - 2 * a * (d - a))
      = (2 * a * a - m) * (m - 2 * (d - a) * (d - a)) := by ring
