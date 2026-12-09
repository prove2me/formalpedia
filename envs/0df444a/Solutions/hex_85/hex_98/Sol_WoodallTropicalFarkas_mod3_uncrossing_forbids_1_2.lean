-- Prove2me | solution 1 for WoodallTropicalFarkas.mod3_uncrossing_forbids_1_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:48:48.950533+00:00
-- url     : https://prove2.me/submissions/f63a6209-9e65-4f5b-8f54-c2193a690cbf

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (aI bI sI : Int)
    (htI : dicutSize 3 aI bI sI = 3)
    (hlo : 0 <= sI) (hhi : sI <= 3) :
    sI = 0 \/ sI = 3 := by
  unfold dicutSize at htI
  omega
