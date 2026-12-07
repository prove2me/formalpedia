-- Prove2me | solution 1 for P2M_PositivityTheory_ThKCT_soEv_of__1dcfd395f60e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:50:36.567643+00:00
-- url     : https://prove2.me/submissions/839d988e-e1fb-49af-a3c2-06f514f10f33

import Definitions.hex_65.hex_15.Def_Development_WeilBound_ThetaLifts_SmallCones_SoZero
import Definitions.hex_f5.hex_cd.Def_Development_WeilBound_ThetaLifts_SmallCones_LinExOf
import Definitions.hex_56.hex_e9.Def_Development_WeilBound_ThetaLifts_SmallCones_SoZeroAOf
import Theorems.hex_a8.hex_90.Thm_PositivityTheory_ThKCT_linEx_of
import Theorems.hex_d6.hex_13.Thm_PositivityTheory_ThKCT_soEv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKCT
namespace PositivityTheory.ThKCT
theorem _root_.solution (hLow : Low) : SoEv := soEv_of linEx_of hLow
end PositivityTheory.ThKCT
