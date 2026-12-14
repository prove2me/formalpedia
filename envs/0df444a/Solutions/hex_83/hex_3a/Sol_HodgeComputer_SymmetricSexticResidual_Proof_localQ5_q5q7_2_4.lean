-- Prove2me | solution 4 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:53.127187+00:00
-- url     : https://prove2.me/submissions/148786d4-8961-4e12-95ae-0b96f0cd3ae2

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk (-4) 10 = true := by
  first | rfl | decide
