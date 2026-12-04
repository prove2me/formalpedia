-- Prove2me | solution 1 for Formalism.L2.SG.Pf.iotaDictC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:58:10.335483+00:00
-- url     : https://prove2.me/submissions/4bde6997-05e6-4f76-bdde-72320a5f21d9

import Mathlib
import Definitions.hex_2e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeRA
import Definitions.hex_bf.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictOut
import Theorems.hex_3e.hex_e4.Thm_Formalism_L2_SG_Pf_iotaBridgeRAC_holds
import Theorems.hex_db.hex_5e.Thm_Formalism_L2_SG_Pf_iotaDictC_holds_of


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
theorem _root_.solution : IotaDictC := iotaDictC_holds_of iotaBridgeRAC_holds
end Formalism.L2.SG.Pf
