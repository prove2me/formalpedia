-- Prove2me | solution 1 for Formalism.L2.SG.Pf.iotaDictAllC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:51:35.852107+00:00
-- url     : https://prove2.me/submissions/58af0080-0d24-497f-a124-80cfd4274152

import Mathlib
import Definitions.hex_2e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeRA
import Definitions.hex_bf.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictOut
import Theorems.hex_3e.hex_e4.Thm_Formalism_L2_SG_Pf_iotaBridgeRAC_holds
import Theorems.hex_1d.hex_a8.Thm_Formalism_L2_SG_Pf_iotaDictAllC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution : IotaDictAllC := iotaDictAllC_of iotaBridgeRAC_holds
end Formalism.L2.SG.Pf
