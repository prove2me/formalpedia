-- Prove2me | solution 1 for NRR.SignedInterval.coord_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:54.152417+00:00
-- url     : https://prove2.me/submissions/2d60be3b-b921-4180-ae12-4fe4db7283f0

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : coord left = -1 := rfl
end NRR.SignedInterval
