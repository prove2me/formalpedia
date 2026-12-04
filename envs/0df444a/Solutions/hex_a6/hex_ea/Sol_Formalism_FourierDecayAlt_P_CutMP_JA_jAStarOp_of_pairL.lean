-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jAStarOp_of_pairL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:18.808773+00:00
-- url     : https://prove2.me/submissions/4cd730a8-c52e-41d2-a630-e1e2ad918a9a

import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
import Definitions.hex_f0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpFundQ
import Definitions.hex_74.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecFinal
import Definitions.hex_32.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpOfPair
import Theorems.hex_8f.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_fundamental_quadratic_identity
import Theorems.hex_49.hex_63.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_jAStarOp_of_parts
import Theorems.hex_e5.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_model_adjoint_identity_holds
import Theorems.hex_59.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_self_adjoint_section_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (h : SA.SAPairL) : JAStarOp :=
  SA.jAStarOp_of_parts SA.model_adjoint_identity_holds self_adjoint_section_holds h SA.fundamental_quadratic_identity
end Formalism.FourierDecayAlt.P.CutMP.JA
