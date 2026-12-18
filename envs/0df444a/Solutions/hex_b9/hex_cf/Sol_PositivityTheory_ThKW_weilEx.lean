-- Prove2me | solution 1 for PositivityTheory.ThKW.weilEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:33:25.019358+00:00
-- url     : https://prove2.me/submissions/c1afc58e-8c63-4cd5-b785-f4a116ef7478

import Definitions.hex_ba.hex_73.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_WeilEx
import Definitions.hex_b0.hex_a7.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilEx
import Theorems.hex_20.hex_fa.Thm_PositivityTheory_ThKW_S_weilEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.ThKW
theorem _root_.solution : PositivityTheory.ThKG.Tow.WeilEx := PositivityTheory.ThKW.S.weilEx
end PositivityTheory.ThKW
