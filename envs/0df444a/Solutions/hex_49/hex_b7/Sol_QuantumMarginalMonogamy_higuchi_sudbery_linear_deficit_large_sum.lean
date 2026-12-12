-- Prove2me | solution 1 for QuantumMarginalMonogamy.higuchi_sudbery_linear_deficit_large_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:05:28.360937+00:00
-- url     : https://prove2.me/submissions/18fc7839-0779-424b-a2b7-f6bab8b896cc

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (s lamK S Qsum : Int)
    (hs : 0 < s) (hS_gt : s < 2 * S)
    (hQsum_lb : 2 * s * S ≤ Qsum) :
    s * (2 * S - s) ≤ Qsum - 4 * lamK * (s - lamK) ∧
    0 < Qsum - 4 * lamK * (s - lamK) := by
  have h1 : 0 ≤ (s - 2 * lamK) ^ 2 := sq_nonneg _
  have h2 : 0 < s * (2 * S - s) := mul_pos hs (by linarith)
  have : s * (2 * S - s) ≤ Qsum - 4 * lamK * (s - lamK) := by nlinarith
  exact ⟨this, by linarith⟩
