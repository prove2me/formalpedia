-- Prove2me | solution 1 for QuantumBiologicalClocks.T22_small_affinity_tur_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:40.585454+00:00
-- url     : https://prove2.me/submissions/508190c0-7c92-4206-81f3-9ab717c5d1e9

import Mathlib.Tactic

theorem solution (p q : Int) :
    4 * (q + p) - 3 * (3 * q + p) = -(5 * q - p) := by
  first | omega | nlinarith [sq_nonneg 1] | (constructor <;> omega) | norm_num
