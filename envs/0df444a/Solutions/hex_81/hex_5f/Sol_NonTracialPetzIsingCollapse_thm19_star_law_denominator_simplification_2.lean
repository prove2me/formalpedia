-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm19_star_law_denominator_simplification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:59:53.676319+00:00
-- url     : https://prove2.me/submissions/aa3ac38c-8011-4305-b11b-da8b384baae3

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (s k : Int) :
    (2 * s + k) * (2 * s + k) - k * k = 4 * s * (s + k) := by
  grind
