-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jALocAdj_of_adjComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:35.717993+00:00
-- url     : https://prove2.me/submissions/8f7a1486-c44b-47bb-a3db-9c21a94b614a

import Definitions.hex_51.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdj
import Definitions.hex_e9.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsOp
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
import Definitions.hex_50.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsTheta
import Definitions.hex_fb.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdjProof
import Theorems.hex_01.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_agreement_on_domain_holds
import Theorems.hex_6c.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_operator_in_class_holds
import Theorems.hex_84.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_thetaJ_of_adjComm
import Theorems.hex_96.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jALocAdj_of_tools


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (h : FFS.AdjComm) : JALocAdj :=
  jALocAdj_of_tools LT.operator_in_class_holds LT.agreement_on_domain_holds (LT.thetaJ_of_adjComm h)
end Formalism.FourierDecayAlt.P.CutMP.JA
