-- Prove2me | solution 1 for KilledVonMisesBridge.single_bessel_R_sq_and_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:08:37.238081+00:00
-- url     : https://prove2.me/submissions/52a51f2f-e708-4aba-8cb5-28ca8235153e

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (c0 s0 cs ss Q : Rat)
    (hc0 : c0 * c0 + s0 * s0 = 1)
    (hcs : cs * cs + ss * ss = 1) :
    let c1 := c0 * cs - s0 * ss
    let c2 := c0 * cs + s0 * ss
    let ca := 1 - 2 * Q
    let P := ss * ss
    let R2 := c1 * c1 + c2 * c2 + 2 * c1 * c2 * ca
    c1 * c2 = c0 * c0 - P ∧
    R2 = 4 * (c0 * c0 * (1 - P - Q) + P * Q) ∧
    4 * c0 * c0 - R2 = 4 * c0 * c0 * P + 4 * (c1 * c2) * Q := by
  refine ⟨?_, ?_, ?_⟩ <;> grind
