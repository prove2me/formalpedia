-- Prove2me | solution 4 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:52.860756+00:00
-- url     : https://prove2.me/submissions/873755ab-e41c-4c59-ab02-77a66b3a673a

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk 16 10 = true := by
  first | rfl | decide
