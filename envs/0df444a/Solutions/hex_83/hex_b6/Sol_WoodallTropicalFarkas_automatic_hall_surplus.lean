-- Prove2me | solution 1 for WoodallTropicalFarkas.automatic_hall_surplus
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:49:34.130683+00:00
-- url     : https://prove2.me/submissions/02af9fdd-2f8f-444f-b0a5-8dd5d450d3e5

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (a1 a2 b bPriv cA2 : Int)
    (hpriv : b - bPriv <= a1)
    (hmdicut : a2 - bPriv + cA2 >= 1) :
    (a1 + a2) - b + cA2 >= 1 := by
  omega
