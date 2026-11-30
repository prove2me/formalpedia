-- Prove2me | solution 1 for NRR.SignedInterval.coord_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:49:54.077221+00:00
-- url     : https://prove2.me/submissions/eeb1ec38-2deb-4024-9c5c-406264b41f52

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : coord right = 1 := rfl
end NRR.SignedInterval
