-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.second_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:12:52.244466+00:00
-- url     : https://prove2.me/submissions/b9b911f2-7c59-4d37-ac52-494f6ec1a865

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_34.hex_05.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_second_expansion_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.ExpansionSecondCaseFromComponents :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.second_expansion_of_parts
end Formalism.FourierDecayAlt.P
