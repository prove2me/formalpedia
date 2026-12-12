-- Prove2me | solution 1 for QuantumMarginalMonogamy.shadow_dual_n10_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:08:03.3285+00:00
-- url     : https://prove2.me/submissions/123704d1-7d38-49ce-af39-a31008afc5fa

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (A1 A2 A3 A4 A5 : Int)
    (hS10 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - A5)
    (hS8 : 0 ≤ 90 - 54 * A1 + 26 * A2 - 6 * A3 - 6 * A4 + 5 * A5)
    (hW2 : 0 ≤ 45 - 18 * A1 + 4 * A2)
    (hW3 : 0 ≤ -120 + 72 * A1 - 32 * A2 + 8 * A3)
    (hT3 : 0 ≤ 8 * A3 - 120) :
    12 ≤ A5 := by
  have hid :
      12 * (A5 - 12)
        = 18 * (2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - A5)
        + 6 * (90 - 54 * A1 + 26 * A2 - 6 * A3 - 6 * A4 + 5 * A5)
        + 8 * (45 - 18 * A1 + 4 * A2)
        + 7 * (-120 + 72 * A1 - 32 * A2 + 8 * A3)
        + 2 * (8 * A3 - 120) := by
    grind
  omega
