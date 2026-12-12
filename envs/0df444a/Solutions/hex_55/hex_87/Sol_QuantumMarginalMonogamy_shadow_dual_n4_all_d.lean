-- Prove2me | solution 1 for QuantumMarginalMonogamy.shadow_dual_n4_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:07:23.71393+00:00
-- url     : https://prove2.me/submissions/a006de85-aa8f-45a0-bd1d-01757559bb84

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (d A1 A2 : Int) (hd : 2 ≤ d)
    (hS4 : 0 ≤ 2 - 2 * A1 + A2)
    (hW1 : 0 ≤ d * A1 - 4) :
    2 * (A1 - 1) ≤ A2 ∧
    2 * (4 - d) ≤ d * A2 := by
  have h1 : 2 * (A1 - 1) ≤ A2 := by omega
  have hcomb : d * A2 - 2 * (4 - d) = d * (2 - 2 * A1 + A2) + 2 * (d * A1 - 4) := by grind
  have hm1 : 0 ≤ d * (2 - 2 * A1 + A2) := Int.mul_nonneg (by omega) hS4
  exact ⟨h1, by omega⟩
