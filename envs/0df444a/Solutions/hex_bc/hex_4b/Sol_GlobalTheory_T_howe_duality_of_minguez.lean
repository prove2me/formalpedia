-- Prove2me | solution 1 for GlobalTheory.T.howe_duality_of_minguez
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:27.275634+00:00
-- url     : https://prove2.me/submissions/57f9337e-ce9d-43bc-bc02-0f94ebb6591f

import Mathlib
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Theorems.hex_71.hex_01.Thm_GlobalTheory_HoweBridge_main
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_HoweZero_main
import Theorems.hex_37.hex_4b.Thm_GlobalTheory_OmTwist_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.MinguezThetaGL → GlobalTheory.Published.HoweDualityGL := by
  first | exact @GlobalTheory.HoweBridge.main | exact GlobalTheory.HoweBridge.main | (intros; apply GlobalTheory.HoweBridge.main <;> assumption)
end _root_.GlobalTheory.T
