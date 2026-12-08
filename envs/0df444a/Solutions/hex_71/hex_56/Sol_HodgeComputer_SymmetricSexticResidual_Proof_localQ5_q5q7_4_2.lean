-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:55.490671+00:00
-- url     : https://prove2.me/submissions/48ebf7b3-1097-471b-bd53-02e8822b7bb3

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk 16 10 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
