-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_t_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:53.742831+00:00
-- url     : https://prove2.me/submissions/d9497e1a-303c-47b7-8466-937befc0ee7d

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterTChunk (-5) 2 = true := by
  first | rfl | decide
