-- Prove2me | solution 2 for ExteriorOperatorJensen.noncommuting_repeated_block_d4_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:12:20.694289+00:00
-- url     : https://prove2.me/submissions/27ff7c56-365d-4272-af1c-0f1a8d98ae0d

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    3 * 64 = 192 ∧ 32 * 64 = 2048 ∧ 245 > 192 ∧ 245 - 192 = 53 := by
  decide
