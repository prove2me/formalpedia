-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.leading_term_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:13:08.386048+00:00
-- url     : https://prove2.me/submissions/8bb9e60e-56b4-4d99-b798-26d9b9cef4f3

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_bb.hex_cc.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_leading_term_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.LeadAA :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.leading_term_identity
end Formalism.FourierDecayAlt.P
