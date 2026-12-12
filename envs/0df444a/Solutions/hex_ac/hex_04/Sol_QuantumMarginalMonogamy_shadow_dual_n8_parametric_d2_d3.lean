-- Prove2me | solution 1 for QuantumMarginalMonogamy.shadow_dual_n8_parametric_d2_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:07:35.106928+00:00
-- url     : https://prove2.me/submissions/1e96affa-c8b5-413e-85cb-0f5ebda7c5aa

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (d A1 A2 A3 A4 : Int)
    (hd : d = 2 ∨ d = 3)
    (hS8 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + A4)
    (hW2 : 0 ≤ 28 - 7 * d * A1 + d ^ 2 * A2)
    (hW3 : 0 ≤ -56 + 21 * d * A1 - 6 * d ^ 2 * A2 + d ^ 3 * A3)
    (hT3 : 0 ≤ d ^ 3 * A3 - 56) :
    2 * (56 - 28 * d + 8 * d ^ 2 - d ^ 3) ≤ d ^ 3 * A4 := by
  have hid :
      21 * (d ^ 3 * A4 - 2 * (56 - 28 * d + 8 * d ^ 2 - d ^ 3))
        = 21 * d ^ 3 * (2 - 2 * A1 + 2 * A2 - 2 * A3 + A4)
        + 6 * d * (7 - 2 * d) * (28 - 7 * d * A1 + d ^ 2 * A2)
        + 2 * d * (7 - d) * (-56 + 21 * d * A1 - 6 * d ^ 2 * A2 + d ^ 3 * A3)
        + 2 * (d ^ 2 - 7 * d + 21) * (d ^ 3 * A3 - 56) := by
    grind
  rcases hd with rfl | rfl
  · omega
  · omega
