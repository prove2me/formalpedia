-- Prove2me | solution 2 for SchmidtHolonomyMatching.T32_alpha_theta_strictly_beats_binary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:40:07.412098+00:00
-- url     : https://prove2.me/submissions/693685ce-b658-4b23-a252-41b540dc8aa9

import Mathlib.Tactic

theorem solution (d : Int) (hd : 2 ≤ d) :
    (d + 1) * (2 * d - 1) < 2 * (d * d + d - 1) ∧
    d * (2 * d - 1) < 2 * (d * d + d - 1) := by
  constructor <;> nlinarith
