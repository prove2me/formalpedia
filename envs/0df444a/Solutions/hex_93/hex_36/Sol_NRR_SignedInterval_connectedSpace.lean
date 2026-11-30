-- Prove2me | solution 1 for NRR.SignedInterval.connectedSpace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:55.366322+00:00
-- url     : https://prove2.me/submissions/9115eeb0-d21c-48e2-b8e5-bba2167673df

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : ConnectedSpace SignedInterval := inferInstance
end NRR.SignedInterval
