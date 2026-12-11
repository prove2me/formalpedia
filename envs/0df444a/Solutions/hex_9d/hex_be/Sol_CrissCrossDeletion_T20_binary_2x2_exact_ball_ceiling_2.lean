-- Prove2me | solution 2 for CrissCrossDeletion.T20_binary_2x2_exact_ball_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:33:16.601109+00:00
-- url     : https://prove2.me/submissions/b5223755-bb13-488c-813a-320b1ad14943

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    npow 2 ((2 - 1) * (2 - 1)) = 2 ∧ npow 2 ((2 - 1) * (3 - 1)) = 4 := by
  decide
