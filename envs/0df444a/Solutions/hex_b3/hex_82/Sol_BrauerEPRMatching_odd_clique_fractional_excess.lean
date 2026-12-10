-- Prove2me | solution 1 for BrauerEPRMatching.odd_clique_fractional_excess
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:56:04.37479+00:00
-- url     : https://prove2.me/submissions/d8a6877e-d64b-4b65-bc8e-1754df893472

import Mathlib.Tactic

theorem solution (r d : Int) :
    (2 * r + 1) * (2 * r + d - 1) - 2 * (r * (2 * r + d)) = d - 1 := by
  ring
