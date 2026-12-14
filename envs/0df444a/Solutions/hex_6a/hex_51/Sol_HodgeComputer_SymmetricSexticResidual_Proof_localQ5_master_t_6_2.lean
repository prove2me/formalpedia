-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_t_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:53.281856+00:00
-- url     : https://prove2.me/submissions/2bddbb5a-d85b-441d-b18d-603712851090

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterTChunk (3) 2 = true := by
  first | rfl | decide
