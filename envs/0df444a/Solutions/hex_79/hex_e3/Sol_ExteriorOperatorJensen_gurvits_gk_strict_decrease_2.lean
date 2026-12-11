-- Prove2me | solution 2 for ExteriorOperatorJensen.gurvits_gk_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:12:49.24693+00:00
-- url     : https://prove2.me/submissions/a9ed854a-21a7-4cee-9536-84e0aed7de71

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    1 * 9 > 4 * 2 ∧ 4 * 64 > 27 * 9 ∧ 27 * 625 > 256 * 64 := by
  decide
