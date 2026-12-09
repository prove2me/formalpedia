-- Prove2me | solution 2 for ProportionalBipartite.thm12_step5a_zero_singletons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:48:17.311582+00:00
-- url     : https://prove2.me/submissions/6413e39c-9c2b-4759-8fdc-48a2cb1f914a

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k a1 c_distinct : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (h_pairs : 2 * (k - a1) ≤ 2 * k - 4)
    (h_max_colors : c_distinct ≤ (k - a1) + ((2 * k - 4) - 2 * (k - a1)))
    (h_u2_need : k - 1 ≤ c_distinct) : False := by
  omega
