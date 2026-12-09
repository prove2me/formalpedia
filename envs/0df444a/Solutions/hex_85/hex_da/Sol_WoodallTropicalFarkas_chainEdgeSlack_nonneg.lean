-- Prove2me | solution 1 for WoodallTropicalFarkas.chainEdgeSlack_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:53:42.486654+00:00
-- url     : https://prove2.me/submissions/4a047d9e-0283-46f3-8854-088fb96c28ab

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau i j : Int)
    (hi1 : i <= tau - 1) (hj0 : 0 <= j) :
    chainEdgeSlack tau i j >= 0 := by
  unfold chainEdgeSlack
  split <;> split <;> omega
