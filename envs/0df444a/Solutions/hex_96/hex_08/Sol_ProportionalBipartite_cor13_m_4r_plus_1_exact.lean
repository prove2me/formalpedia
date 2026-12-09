-- Prove2me | solution 1 for ProportionalBipartite.cor13_m_4r_plus_1_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:47:10.416192+00:00
-- url     : https://prove2.me/submissions/ea1a7625-97e0-4978-ab7d-e9d32a908b37

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (r : Nat) :
    1 + ((4 * r + 1) + 1) / 2 = 2 + (4 * r + 1) / 2 := by omega
