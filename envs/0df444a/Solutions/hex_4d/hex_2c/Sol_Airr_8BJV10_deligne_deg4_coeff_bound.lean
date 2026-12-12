-- Prove2me | solution 1 for Airr_8BJV10.deligne_deg4_coeff_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:37:47.873938+00:00
-- url     : https://prove2.me/submissions/40847909-b9c3-4e98-bf55-3a00e3343f9f

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    96 * 19 ^ 2 < 500000003 ∧ 2 * (96 * 19 ^ 2) < 1000000007 := by
  decide
