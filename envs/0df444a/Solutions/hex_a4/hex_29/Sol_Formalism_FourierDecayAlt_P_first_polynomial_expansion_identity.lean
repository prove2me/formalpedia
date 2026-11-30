-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_polynomial_expansion_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:24:26.375325+00:00
-- url     : https://prove2.me/submissions/c46dd7f6-71e6-41e9-9337-8c5a077cb284

import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Definitions.hex_7c.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordMonicExtraction
import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Theorems.hex_cb.hex_a0.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_first_polynomial_expansion_formula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.PositionExpansionTopCoefficients := Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion.first_polynomial_expansion_formula
end Formalism.FourierDecayAlt.P
