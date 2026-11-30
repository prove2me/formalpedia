-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.oneRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T17:03:37.684131+00:00
-- url     : https://prove2.me/submissions/e4144c92-a2ff-42b3-a75d-fb13387faec2

import Definitions.hex_6d.hex_fb.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffQuadSer
import Definitions.hex_33.hex_4a.Def_Formalism_GaussJetBounds_GaussJetProofs_MfactEqProdUniv
import Definitions.hex_9c.hex_e1.Def_Formalism_GaussJetBounds_GaussJetProofs_OneRow
import Definitions.hex_79.hex_be.Def_Formalism_GaussJetBounds_GaussJetProofs_FirstRowMinorDegreeLeOne
import Definitions.hex_7b.hex_b3.Def_Formalism_GaussJetBounds_GaussJetProofs_IntegralOperatorsOnJets
import Definitions.hex_68.hex_e7.Def_Formalism_GaussJetBounds_GaussJetProofs_GaussB
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Theorems.hex_97.hex_c2.Thm_Formalism_DworkPowerSeriesWeights_one_row_bound
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism Formalism.DworkPowerSeriesWeights
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution : OneRow.{u} := one_row_bound
end Formalism.DworkPowerSeriesWeights
