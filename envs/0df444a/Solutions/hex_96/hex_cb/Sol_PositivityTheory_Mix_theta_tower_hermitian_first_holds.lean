-- Prove2me | solution 1 for PositivityTheory.Mix.theta_tower_hermitian_first_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:37:47.681632+00:00
-- url     : https://prove2.me/submissions/7f39fd2b-b535-4fcc-86f6-c2e262045073

import Definitions.hex_ed.hex_d8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LeavesX
import Definitions.hex_2b.hex_b0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdelicEstimatesHolds
import Definitions.hex_a3.hex_d9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ThetaTowerHermitianSecondHolds
import Theorems.hex_22.hex_50.Thm_PositivityTheory_Mix_adelic_estimates_holds
import Theorems.hex_85.hex_c8.Thm_PositivityTheory_ThKF0_Chr_theta_tower_hermitian_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Mix
theorem _root_.solution : type_of% (PositivityTheory.ThKF0.Chr.theta_tower_hermitian_first PositivityTheory.Mix.adelic_estimates_holds) := PositivityTheory.ThKF0.Chr.theta_tower_hermitian_first PositivityTheory.Mix.adelic_estimates_holds
end PositivityTheory.Mix
