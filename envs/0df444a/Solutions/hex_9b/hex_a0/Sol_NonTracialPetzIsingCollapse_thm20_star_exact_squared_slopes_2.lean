-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm20_star_exact_squared_slopes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:00:10.303314+00:00
-- url     : https://prove2.me/submissions/676218eb-bed5-4881-817d-24164da11092

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution :
    (1 * 1 : Int) * 2 = 1 * (1 + 1) ∧
    (2 * 2 : Int) * 3 = 4 * (2 + 1) ∧
    (3 * 3 : Int) * 4 = 9 * (3 + 1) ∧
    (8 * 8 : Int) * 9 = 64 * (8 + 1) := by
  decide
