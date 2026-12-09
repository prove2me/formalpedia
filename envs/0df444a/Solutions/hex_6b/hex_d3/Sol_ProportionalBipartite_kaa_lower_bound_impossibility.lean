-- Prove2me | solution 1 for ProportionalBipartite.kaa_lower_bound_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:47:20.951149+00:00
-- url     : https://prove2.me/submissions/b3b54cbc-1a8d-49bb-a7f2-79e86037a3d8

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (a : Nat) (ha : 2 ≤ a) :
    ¬ (a - 1 ≤ a - 2) := by omega
