-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm24_K2_taylor_expansion_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:41:43.019693+00:00
-- url     : https://prove2.me/submissions/15b663b7-d9cc-4aef-b04b-af154e43e90b

import Mathlib
theorem solution (h d : Int) :
    let g := 1 + d
    let K := 27 + 9 * d - (32 * h * h + 3) * d * d
    let lhs := 16 * g * K * K * K
               - 144 * (6 * g * g + 8 * g + 1) * K * K
               + 5184 * (2 * g * g * g + 9 * g * g + 6 * g + 1) * K
               - 46656 * (2 * g + 1) * (2 * g + 1) * (2 * g + 1)
               + 186624 * h * h * d * d * (2 * g + 3)
               - 20736 * h * h * d * d * K
    let Q := -524288 * d * d * d * d * h * h * h * h * h * h
             - 147456 * d * d * d * d * h * h * h * h
             - 13824 * d * d * d * d * h * h
             - 432 * d * d * d * d
             - 524288 * d * d * d * h * h * h * h * h * h
             - 589824 * d * d * d * h * h * h * h
             - 96768 * d * d * d * h * h
             - 4320 * d * d * d
             - 1179648 * d * d * h * h * h * h
             - 179712 * d * d * h * h
             - 6480 * d * d
             - 221184 * d * h * h * h * h
             - 311040 * d * h * h
             + 7776 * d
             - 435456 * h * h
             + 11664
    lhs = d * d * d * Q := by
  intro g K lhs Q
  simp only [g, K, lhs, Q]
  ring