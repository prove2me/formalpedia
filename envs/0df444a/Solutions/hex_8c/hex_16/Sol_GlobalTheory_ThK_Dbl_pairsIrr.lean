-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.pairsIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:58:22.973374+00:00
-- url     : https://prove2.me/submissions/d67162bf-7475-49f6-82ae-32567e15ca70

import Definitions.hex_5c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsIrrOfArch
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Definitions.hex_68.hex_80.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_TendstoIndMul
import Definitions.hex_0f.hex_a6.Def_Development_WeilBound_ThetaLifts_SmallCones_SoStab
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Definitions.hex_98.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsFin
import Theorems.hex_d1.hex_ec.Thm_GlobalTheory_ThK_Dbl_pairsIrr_of_arch
import Theorems.hex_97.hex_da.Thm_PositivityTheory_ThKF_A_archOp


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
theorem _root_.solution : PairsIrr := pairsIrr_of_arch PositivityTheory.ThKF.A.archOp
end GlobalTheory.ThK.Dbl
