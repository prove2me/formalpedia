-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.chain_first_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:44:44.078262+00:00
-- url     : https://prove2.me/submissions/2ed7ff64-06e8-46ed-aac9-cbd05c94c301

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_89.hex_23.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_chain_first_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.LastColumnChain :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.chain_first_identity
end Formalism.FourierDecayAlt.P
