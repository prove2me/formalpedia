-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:33:20.088753+00:00
-- url     : https://prove2.me/submissions/50c2b5fc-c549-4940-b163-4cdddf8c5778

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk (-4) 10 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
