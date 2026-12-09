-- Prove2me | solution 1 for ProportionalBipartite.thm12_step2_no_unsaturated_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:36.181967+00:00
-- url     : https://prove2.me/submissions/13c6df9b-7814-4fad-9b67-bf3c8325d208

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k s_size bfree_size : Nat)
    (hk : 3 ≤ k)
    (hS : k - 1 ≤ s_size)
    (hBfree : k - 1 ≤ bfree_size)
    (hsum : s_size + bfree_size = 2 * k - 3) : False := by omega
