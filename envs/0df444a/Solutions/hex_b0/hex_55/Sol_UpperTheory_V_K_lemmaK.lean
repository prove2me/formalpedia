-- Prove2me | solution 1 for UpperTheory.V.K.lemmaK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:38:28.376435+00:00
-- url     : https://prove2.me/submissions/df080cc7-5fb9-4840-abab-554001c181b6

import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Reduction
import Definitions.hex_c7.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_TorsMain
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DepthZeroSupport
import Definitions.hex_1b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PoitouTateDualityOfNormalised
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaKOfPublished
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_aa.hex_ab.Thm_UpperTheory_V_KT_torsMain
import Theorems.hex_ee.hex_07.Thm_UpperTheory_V_K_lemmaK_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.GaloisCohomology
open UpperTheory UpperTheory.V UpperTheory.V.K
namespace UpperTheory.V.K
theorem _root_.solution (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK) (hK : KBridge) :
    ∃ CK : ℝ, 0 < CK ∧ LemmaK CK :=
  lemmaK_of hP hF hT hK UpperTheory.V.KT.torsMain
end UpperTheory.V.K
