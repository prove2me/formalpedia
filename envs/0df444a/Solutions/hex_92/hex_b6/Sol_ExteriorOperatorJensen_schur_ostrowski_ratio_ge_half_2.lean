-- Prove2me | solution 2 for ExteriorOperatorJensen.schur_ostrowski_ratio_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:13:06.015313+00:00
-- url     : https://prove2.me/submissions/9c411b3a-bf9f-4b97-b1ec-6e56c3a0f69c

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (d : Int) (hd : 2 ≤ d) :
    d ≤ 2 * (d - 1) := by
  omega
