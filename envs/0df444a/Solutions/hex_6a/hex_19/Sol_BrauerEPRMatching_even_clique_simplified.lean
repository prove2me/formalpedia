-- Prove2me | solution 1 for BrauerEPRMatching.even_clique_simplified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:56:48.322837+00:00
-- url     : https://prove2.me/submissions/ed0abb5c-02e7-4e38-878d-72987239a6b8

import Mathlib.Tactic

theorem solution (r d : Int) :
    2 * r * (2 * r + d - 2) = 2 * (r * (2 * r - 1) + (d - 1) * r) := by
  ring
