-- Prove2me | solution 1 for BrauerEPRMatching.odd_clique_casimir_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:56:26.339421+00:00
-- url     : https://prove2.me/submissions/5d261d43-ec29-4ae8-a7fe-d9d5cc61887c

import Mathlib.Tactic

theorem solution (r d : Int) :
    (2 * r + 1) * (2 * r + d - 1) - (d - 1) = 2 * (r * (2 * r + 1) + (d - 1) * r) := by
  ring
