-- Prove2me | solution 1 for CrissCrossDeletion.T20_binary_2x2_exact_ball_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:32:28.487334+00:00
-- url     : https://prove2.me/submissions/4de3d8cd-6c87-4e33-81da-82867c8efd15

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    npow 2 ((2 - 1) * (2 - 1)) = 2 ∧ npow 2 ((2 - 1) * (3 - 1)) = 4 := by
  decide
