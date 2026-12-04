-- Prove2me | solution 1 for P2M_CompanionTheory_Lime_BM_wuDecayOfGap_holds__2564b89370d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:02:54.485534+00:00
-- url     : https://prove2.me/submissions/9b4e670e-9c09-4b8f-bce6-d9e1c39e3b88

import Definitions.hex_6f.hex_12.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_UniqGapOfBmu
import Definitions.hex_c7.hex_1d.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGapAlt
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Theorems.hex_20.hex_2d.Thm_CompanionTheory_Bmu_besselMapUniqGap
import Theorems.hex_23.hex_69.Thm_CompanionTheory_Lime_BM_wuDecayOfGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.BasicNotions
namespace CompanionTheory.Lime.BM
theorem _root_.solution : Formalism.L2.SG.Pf.WuDecayOfGap := wuDecayOfGap CompanionTheory.Bmu.besselMapUniqGap
end CompanionTheory.Lime.BM
