-- Prove2me | solution 2 for ProportionalBipartite.thm12_step2_no_unsaturated_singleton
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:47:36.822723+00:00
-- url     : https://prove2.me/submissions/2731c51e-b024-4cda-838d-f4336f3e6356

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k s_size bfree_size : Nat)
    (hk : 3 ≤ k)
    (hS : k - 1 ≤ s_size)
    (hBfree : k - 1 ≤ bfree_size)
    (hsum : s_size + bfree_size = 2 * k - 3) : False := by
  omega
