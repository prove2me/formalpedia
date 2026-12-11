-- Prove2me | solution 1 for QuantumBiologicalClocks.T20_fano_min_identity_at_ystar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:41.523686+00:00
-- url     : https://prove2.me/submissions/ae208e26-a11d-4aed-8805-052be6f27b40

import Mathlib.Tactic

theorem solution (a : Int) :
    (1 + a + (1 + a)) * (1 + a + (1 + a)) = 4 * ((1 + a) * (1 + a)) := by
  first | omega | nlinarith [sq_nonneg 1] | (constructor <;> omega) | norm_num
