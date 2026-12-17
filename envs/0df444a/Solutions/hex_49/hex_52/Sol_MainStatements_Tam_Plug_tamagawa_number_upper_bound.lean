-- Prove2me | solution 1 for MainStatements.Tam.Plug.tamagawa_number_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:23.017481+00:00
-- url     : https://prove2.me/submissions/88d675b5-7dd7-479c-ab63-a5e09a9a453d

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_a9.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_Imports
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ArchimedeanTamagawaUpperBound
import Definitions.hex_50.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberUpperBound
import Definitions.hex_38.hex_08.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberUpperBoundAlt
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_4d.hex_51.Thm_GlobalTheory_TwU_KapLawLt_stab
import Theorems.hex_ca.hex_11.Thm_MainStatements_Tam_num
import Theorems.hex_25.hex_51.Thm_MainStatements_Tam_stab
import Theorems.hex_04.hex_77.Thm_MainStatements_Tam_tamagawa_number_upper_bound
import Theorems.hex_5a.hex_9e.Thm_MainStatements_Tam_vol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.Tam MainStatements.Tam.Plug
namespace MainStatements.Tam.Plug
theorem _root_.solution : _root_.MainStatements.Tam.ArchimedeanTamagawaUpperBound := _root_.MainStatements.Tam.tamagawa_number_upper_bound MainStatements.Tam.vol MainStatements.Tam.stab MainStatements.Tam.num
end MainStatements.Tam.Plug
