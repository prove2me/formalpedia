-- Prove2me | solution 1 for QuantumBiologicalClocks.T23_book_taylor_coeff_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:39.617421+00:00
-- url     : https://prove2.me/submissions/a7f4de13-cf93-4024-b7c1-50df90c27082

import Mathlib.Tactic

theorem solution (k : Int) (hk : 2 ≤ k) :
    3 * (2 * k - 1) - (2 * k + 1) = 4 * (k - 1) ∧ 0 < 4 * (k - 1) := by
  first | omega | nlinarith [sq_nonneg 1] | (constructor <;> omega) | norm_num
