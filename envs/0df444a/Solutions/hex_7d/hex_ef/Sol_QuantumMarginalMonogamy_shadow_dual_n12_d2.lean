-- Prove2me | solution 1 for QuantumMarginalMonogamy.shadow_dual_n12_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:08:15.008168+00:00
-- url     : https://prove2.me/submissions/7ebdc9c3-fd30-4883-9ec8-e568107e4a40

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (A1 A2 A3 A4 A5 A6 : Int)
    (hS8 : 0 ≤ 990 - 330 * A1 + 30 * A2 + 54 * A3 - 34 * A4 - 10 * A5 + 15 * A6)
    (hW2 : 0 ≤ 66 - 22 * A1 + 4 * A2)
    (hW3 : 0 ≤ -220 + 110 * A1 - 40 * A2 + 8 * A3)
    (hW4 : 0 ≤ 495 - 330 * A1 + 180 * A2 - 72 * A3 + 16 * A4)
    (hT4 : 0 ≤ 16 * A4 - 495)
    (hT5 : 0 ≤ 32 * A5 - 792) :
    165 ≤ 8 * A6 := by
  have hid :
      30 * (8 * A6 - 165)
        = 16 * (990 - 330 * A1 + 30 * A2 + 54 * A3 - 34 * A4 - 10 * A5 + 15 * A6)
        + 60 * (66 - 22 * A1 + 4 * A2)
        + 144 * (-220 + 110 * A1 - 40 * A2 + 8 * A3)
        + 28 * (495 - 330 * A1 + 180 * A2 - 72 * A3 + 16 * A4)
        + 6 * (16 * A4 - 495)
        + 5 * (32 * A5 - 792) := by
    grind
  omega
