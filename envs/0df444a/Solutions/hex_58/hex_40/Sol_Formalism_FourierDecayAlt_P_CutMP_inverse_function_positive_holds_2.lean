-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.inverse_function_positive_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:50:07.145959+00:00
-- url     : https://prove2.me/submissions/f0b069e5-c61b-4e9f-a6ec-274e2a1fa18e

import Definitions.hex_91.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvMain
import Definitions.hex_4a.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigAP
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Definitions.hex_e5.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvFinal
import Theorems.hex_ae.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_alpha_positive_holds
import Theorems.hex_dd.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_beta_left_positive
import Theorems.hex_d8.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_beta_positive_holds
import Theorems.hex_e2.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutMP_jDRInvFn_of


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
theorem _root_.solution : JDRInvFn :=
  jDRInvFn_of inverse_alpha_positive_holds inverse_beta_positive_holds inverse_beta_left_positive
end Formalism.FourierDecayAlt.P.CutMP
