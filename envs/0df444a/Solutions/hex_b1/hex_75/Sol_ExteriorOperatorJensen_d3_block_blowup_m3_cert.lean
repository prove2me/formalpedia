-- Prove2me | solution 1 for ExteriorOperatorJensen.d3_block_blowup_m3_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:04:53.220509+00:00
-- url     : https://prove2.me/submissions/70dc2840-b9a7-4149-800d-128f943edcb6

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution : 6561 * 64 > 81 * 5120 ∧ 6561 * 3 < 4 * 5120 := by
  decide
