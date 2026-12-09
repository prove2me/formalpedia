-- Prove2me | solution 1 for WoodallTropicalFarkas.chainEdgeSlack_zero_ring
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:53:54.10963+00:00
-- url     : https://prove2.me/submissions/84f1b2f4-65da-4310-b814-361b5c5d802d

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau i : Int) (htau : tau >= 2) :
    chainEdgeSlack tau i i = 0 /\ chainEdgeSlack tau i (i + 1) = 0 /\
    chainEdgeSlack tau (tau - 1) 0 = 0 := by
  unfold chainEdgeSlack
  refine ⟨?_, ?_, ?_⟩
  · split <;> split <;> omega
  · split <;> split <;> omega
  · split <;> split <;> omega
