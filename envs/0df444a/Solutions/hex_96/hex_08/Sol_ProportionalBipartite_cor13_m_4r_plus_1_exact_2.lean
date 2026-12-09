-- Prove2me | solution 2 for ProportionalBipartite.cor13_m_4r_plus_1_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:49:14.048569+00:00
-- url     : https://prove2.me/submissions/69b95fe7-18d0-4ac7-84ef-f3d2158375cf

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (r : Nat) :
    1 + ((4 * r + 1) + 1) / 2 = 2 + (4 * r + 1) / 2 := by
  omega
