-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.inverse_function_minus_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:49.373311+00:00
-- url     : https://prove2.me/submissions/b60b5f4c-77a1-4229-8a56-f251b2569246

import Definitions.hex_91.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvMain
import Definitions.hex_4a.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigAP
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Definitions.hex_e5.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvFinal
import Theorems.hex_56.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_alpha_left_minus
import Theorems.hex_7c.hex_89.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_alpha_minus_holds
import Theorems.hex_22.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_beta_minus_holds
import Theorems.hex_39.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_jDRInvFnM_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : JDRInvFnM :=
  jDRInvFnM_of inverse_alpha_minus_holds inverse_alpha_left_minus inverse_beta_minus_holds
end Formalism.FourierDecayAlt.P.CutMP
