-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm04_general_petz_one_minus_delta_sq_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:56:01.213845+00:00
-- url     : https://prove2.me/submissions/62b30bcc-17a9-4fa9-8c54-1fcc129a841b

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d m : Int) :
    2 * m * (2 * a - d) * (2 * a - d) - (m - 2 * a * (d - a)) * (m - 2 * a * (d - a))
      = (2 * a * a - m) * (m - 2 * (d - a) * (d - a)) := by
  grind
