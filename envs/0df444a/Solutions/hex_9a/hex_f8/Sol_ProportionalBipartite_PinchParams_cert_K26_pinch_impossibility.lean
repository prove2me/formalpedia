-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.cert_K26_pinch_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:44:16.932096+00:00
-- url     : https://prove2.me/submissions/2a55ff43-dfb0-4704-85ae-22cb954db671

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (j : Nat) (hj : j ≤ 2) :
    2 * (2 - j) + 3 ≠ 6 := by omega
