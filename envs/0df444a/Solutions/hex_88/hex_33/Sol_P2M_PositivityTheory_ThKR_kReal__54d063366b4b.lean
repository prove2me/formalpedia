-- Prove2me | solution 1 for P2M_PositivityTheory_ThKR_kReal__54d063366b4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:01:04.110698+00:00
-- url     : https://prove2.me/submissions/63af05ba-6c1a-449d-a10b-ce3de3cf9289

import Definitions.hex_6e.hex_b9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsm
import Definitions.hex_16.hex_77.Def_Development_WeilBound_ThetaLifts_Reductions_LieScalar2
import Definitions.hex_72.hex_42.Def_Development_WeilBound_ThetaLifts_Reductions_KReal
import Theorems.hex_fd.hex_28.Thm_PositivityTheory_KRealA_i_derex
import Theorems.hex_2f.hex_4a.Thm_PositivityTheory_KRealA_kReal_of_lie
import Theorems.hex_45.hex_e7.Thm_PositivityTheory_RL_lieFirst
import Theorems.hex_f6.hex_8b.Thm_PositivityTheory_ThKR_lieSecond2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKR
namespace PositivityTheory.ThKR
theorem _root_.solution (hL : PositivityTheory.ThKR.LocalLift) : GlobalTheory.ThK.KReal :=
  have h2 : GlobalTheory.RealLift.LieSecond := lieSecond2 hL PositivityTheory.KRealA.i_derex
  PositivityTheory.KRealA.kReal_of_lie h2 (PositivityTheory.RL.lieFirst h2)
end PositivityTheory.ThKR
