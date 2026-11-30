-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_polynomial_corollary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:18:21.115838+00:00
-- url     : https://prove2.me/submissions/7fe962b0-5268-4d77-911b-5a451fb7641f

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_5c.hex_83.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_first_polynomial_corollary_identity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.SmallParameterNormBound := Formalism.FourierDecayAlt.P.WordNormLpLemmas.first_polynomial_corollary_identity
end Formalism.FourierDecayAlt.P
