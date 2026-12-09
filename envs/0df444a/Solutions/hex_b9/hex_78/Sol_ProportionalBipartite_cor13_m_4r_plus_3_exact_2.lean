-- Prove2me | solution 2 for ProportionalBipartite.cor13_m_4r_plus_3_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:49:31.322329+00:00
-- url     : https://prove2.me/submissions/6cb92503-ddaf-4bc3-a3ba-c7e551bdddac

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (r : Nat) :
    1 + ((4 * r + 3) + 1) / 2 = 2 + (4 * r + 3) / 2 := by
  omega
