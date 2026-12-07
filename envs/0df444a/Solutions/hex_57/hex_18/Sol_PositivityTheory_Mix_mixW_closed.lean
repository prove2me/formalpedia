-- Prove2me | solution 1 for PositivityTheory.Mix.mixW_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:29.728048+00:00
-- url     : https://prove2.me/submissions/c155c467-fb07-41de-b690-a29728f5577a

import Definitions.hex_11.hex_89.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_MixWOfAdel
import Definitions.hex_2b.hex_b0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdelicEstimatesHolds
import Definitions.hex_a7.hex_f3.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixWClosed
import Theorems.hex_22.hex_50.Thm_PositivityTheory_Mix_adelic_estimates_holds
import Theorems.hex_59.hex_65.Thm_PositivityTheory_ThKF0_mixW_of_adel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Mix
theorem _root_.solution : PositivityTheory.ThKG.MixW := PositivityTheory.ThKF0.mixW_of_adel PositivityTheory.Mix.adelic_estimates_holds
end PositivityTheory.Mix
