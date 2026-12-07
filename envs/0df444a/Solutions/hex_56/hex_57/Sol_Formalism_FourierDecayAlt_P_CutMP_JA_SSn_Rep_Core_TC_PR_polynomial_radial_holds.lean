-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.polynomial_radial_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:14:15.980674+00:00
-- url     : https://prove2.me/submissions/041fc198-8b7e-46ae-af1d-e07ff1383112

import Definitions.hex_70.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRRest
import Definitions.hex_16.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPDecomp
import Definitions.hex_16.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm
import Definitions.hex_6e.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRFinal
import Theorems.hex_24.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_radial_decomposition_holds
import Theorems.hex_ab.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_word_polynomial_vector_holds
import Theorems.hex_7b.hex_00.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_polyRadialS_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
theorem _root_.solution : PolyRadialS := polyRadialS_of CP.radial_decomposition_holds CP.word_polynomial_vector_holds
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
