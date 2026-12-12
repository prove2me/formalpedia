-- Prove2me | solution 2 for QuantumMarginalMonogamy.higuchi_sudbery_linear_deficit_large_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:06:22.494111+00:00
-- url     : https://prove2.me/submissions/07637cc0-35f8-482e-a137-fb64c1ba0a65

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
import Theorems.hex_3e.hex_bf.Thm_QuantumMarginalMonogamy_sq_nonneg

open QuantumMarginalMonogamy

theorem solution
    (s lamK S Qsum : Int)
    (hs : 0 < s) (hS_gt : s < 2 * S)
    (hQsum_lb : 2 * s * S ≤ Qsum) :
    s * (2 * S - s) ≤ Qsum - 4 * lamK * (s - lamK) ∧
    0 < Qsum - 4 * lamK * (s - lamK) := by
  have hqmax : 4 * lamK * (s - lamK) ≤ s ^ 2 := by
    have hsq : 0 ≤ (s - 2 * lamK) ^ 2 := sq_nonneg (s - 2 * lamK)
    have hid : s ^ 2 - 4 * lamK * (s - lamK) = (s - 2 * lamK) ^ 2 := by grind
    omega
  have hgap : s * (2 * S - s) = 2 * s * S - s ^ 2 := by grind
  have hpos : 0 < s * (2 * S - s) := Int.mul_pos hs (by omega)
  exact ⟨by omega, by omega⟩
