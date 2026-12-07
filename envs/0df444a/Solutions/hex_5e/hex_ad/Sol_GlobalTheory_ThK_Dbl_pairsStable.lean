-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.pairsStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:28.366364+00:00
-- url     : https://prove2.me/submissions/b776b285-f71a-4888-ba1f-6c7eb151b711

import Definitions.hex_5c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsIrrOfArch
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Definitions.hex_68.hex_80.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_TendstoIndMul
import Definitions.hex_0f.hex_a6.Def_Development_WeilBound_ThetaLifts_SmallCones_SoStab
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Definitions.hex_98.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsFin
import Theorems.hex_de.hex_5a.Thm_GlobalTheory_ThK_Dbl_pairsStable_of
import Theorems.hex_1c.hex_6c.Thm_PositivityTheory_ThKCT_soStab_of
import Theorems.hex_f6.hex_2d.Thm_PositivityTheory_ThKEnd_Grp_matchStab_of
import Theorems.hex_05.hex_a3.Thm_PositivityTheory_ThKEst_CuspR_level
import Theorems.hex_17.hex_72.Thm_PositivityTheory_ThKEst_level
import Theorems.hex_97.hex_da.Thm_PositivityTheory_ThKF_A_archOp
import Theorems.hex_29.hex_a5.Thm_PositivityTheory_ThKF_pureAct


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
theorem _root_.solution : PairsStable :=
  pairsStable_of (PositivityTheory.ThKEnd.Grp.matchStab_of PositivityTheory.ThKF.A.archOp PositivityTheory.ThKF.pureAct PositivityTheory.ThKEst.level PositivityTheory.ThKCT.soStab_of)
end GlobalTheory.ThK.Dbl
