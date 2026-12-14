-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:12.636369+00:00
-- url     : https://prove2.me/submissions/2e2a2779-6cef-4a5a-9144-5dc423302108

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Bounds = true ∧ SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk (-24) 10 = true := by
  first | rfl | decide
