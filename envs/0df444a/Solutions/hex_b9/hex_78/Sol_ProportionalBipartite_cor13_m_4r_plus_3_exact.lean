-- Prove2me | solution 1 for ProportionalBipartite.cor13_m_4r_plus_3_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:47:15.593344+00:00
-- url     : https://prove2.me/submissions/429e0286-076c-46d9-bce0-096ddd1c74ac

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (r : Nat) :
    1 + ((4 * r + 3) + 1) / 2 = 2 + (4 * r + 3) / 2 := by omega
