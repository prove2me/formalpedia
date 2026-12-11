-- Prove2me | solution 2 for ExteriorOperatorJensen.d3_block_blowup_m3_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:10:50.414902+00:00
-- url     : https://prove2.me/submissions/552dc54c-af26-43a8-b733-055d13b8e5b5

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution : 6561 * 64 > 81 * 5120 ∧ 6561 * 3 < 4 * 5120 := by decide
