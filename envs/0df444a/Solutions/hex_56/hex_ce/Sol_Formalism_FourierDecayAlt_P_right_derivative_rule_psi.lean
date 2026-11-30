-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.right_derivative_rule_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:59:22.859341+00:00
-- url     : https://prove2.me/submissions/72d7e454-4d21-4297-9fca-37d353d09c5a

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_4b.hex_79.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_right_derivative_rule_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.RuleRightDpsi :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.right_derivative_rule_psi
end Formalism.FourierDecayAlt.P
