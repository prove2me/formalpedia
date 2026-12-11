-- Prove2me | solution 1 for NonPerronKyFan.nordhaus_gaddum_proj_diff_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:37:18.3847+00:00
-- url     : https://prove2.me/submissions/318ecf5a-fd5d-40d2-812d-ba3ddb22a328

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (k tr_overlap : Int) (hov : 0 ≤ tr_overlap) :
    (k - 1) + (k - 1) - 2 * tr_overlap ≤ 2 * (k - 1) := by
  omega
