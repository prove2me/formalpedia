-- Prove2me | solution 1 for QuantumMarginalMonogamy.shadow_dual_n12_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:08:26.36555+00:00
-- url     : https://prove2.me/submissions/cee1f1cf-7c87-4b4f-86d1-61bbc6363e6a

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (A1 A2 A3 A4 A5 A6 : Int)
    (hS12 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - 2 * A5 + A6)
    (hW2 : 0 ≤ 66 - 33 * A1 + 9 * A2)
    (hW3 : 0 ≤ -220 + 165 * A1 - 90 * A2 + 27 * A3)
    (hW4 : 0 ≤ 495 - 495 * A1 + 405 * A2 - 243 * A3 + 81 * A4)
    (hW5 : 0 ≤ -792 + 990 * A1 - 1080 * A2 + 972 * A3 - 648 * A4 + 243 * A5)
    (hT5 : 0 ≤ 243 * A5 - 792) :
    52 ≤ 27 * A6 := by
  have hid :
      495 * (27 * A6 - 52)
        = 13365 * (2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - 2 * A5 + A6)
        + 720 * (66 - 33 * A1 + 9 * A2)
        + 612 * (-220 + 165 * A1 - 90 * A2 + 27 * A3)
        + 246 * (495 - 495 * A1 + 405 * A2 - 243 * A3 + 81 * A4)
        + 72 * (-792 + 990 * A1 - 1080 * A2 + 972 * A3 - 648 * A4 + 243 * A5)
        + 38 * (243 * A5 - 792) := by
    grind
  omega
