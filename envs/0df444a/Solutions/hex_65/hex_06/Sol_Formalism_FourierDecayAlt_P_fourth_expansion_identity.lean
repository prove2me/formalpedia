-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.fourth_expansion_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:22:50.158439+00:00
-- url     : https://prove2.me/submissions/4067cf68-e8c8-4828-84e0-ac85c3576bad

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_e7.hex_af.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_fourth_expansion_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.ExpansionDualCovector :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.fourth_expansion_identity
end Formalism.FourierDecayAlt.P
