-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.dpsi_is_derivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:29.759651+00:00
-- url     : https://prove2.me/submissions/46e47dad-2b62-4b86-88f1-4a91230ed0fd

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_6d.hex_10.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_dpsi_is_derivation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.DpsiDerivation :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.dpsi_is_derivation
end Formalism.FourierDecayAlt.P
