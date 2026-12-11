-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm26_s4_tridiagonal_exact_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:01:45.31113+00:00
-- url     : https://prove2.me/submissions/caf05bca-8358-4f69-aa3b-bc70479a326c

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (x : Int) :
    (4 * x - 9) * (6 * x - 1) = 24 * x * x - 58 * x + 9 ∧
    (3 * 6 + 2 * 4 + 1 * 3 : Int) = 29 := by
  grind
