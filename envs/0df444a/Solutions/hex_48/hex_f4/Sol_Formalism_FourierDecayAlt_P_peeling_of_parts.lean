-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.peeling_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:59:13.010573+00:00
-- url     : https://prove2.me/submissions/bd098013-0a14-47a1-a18f-93f30ca7bd54

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_8e.hex_f1.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_peeling_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.PeelOfParts :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.peeling_of_parts
end Formalism.FourierDecayAlt.P
