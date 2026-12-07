-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.badFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:32:10.352621+00:00
-- url     : https://prove2.me/submissions/9a55fb88-1f80-4555-bc97-17455f516c6d

import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_7e.hex_35.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PresDOf
import Definitions.hex_70.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NearUnits
import Definitions.hex_a6.hex_d2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RatEquiv
import Definitions.hex_81.hex_4b.Def_Development_WeilBound_ThetaLifts_TowerModels_StabEx
import Definitions.hex_6c.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFin
import Theorems.hex_12.hex_c7.Thm_GlobalTheory_ThK_Dbl_badFactor_of
import Theorems.hex_4e.hex_8c.Thm_GlobalTheory_ThK_Dbl_bump
import Theorems.hex_97.hex_f4.Thm_GlobalTheory_ThK_Dbl_dblX
import Theorems.hex_7e.hex_fc.Thm_GlobalTheory_ThK_Dbl_vacFix2
import Theorems.hex_49.hex_ec.Thm_PositivityTheory_ThKG_Tow_stabEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution : BadFactor := badFactor_of dblX PositivityTheory.ThKG.Tow.stabEx vacFix2 bump
end GlobalTheory.ThK.Dbl
