-- Prove2me | solution 1 for ExteriorOperatorJensen.noncommuting_repeated_block_d4_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:04:53.852595+00:00
-- url     : https://prove2.me/submissions/ec2a0299-0b72-4acd-8558-0dec20cbcc4b

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    3 * 64 = 192 ∧ 32 * 64 = 2048 ∧ 245 > 192 ∧ 245 - 192 = 53 := by
  decide
