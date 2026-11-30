-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_polynomial_degree_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:42:53.710967+00:00
-- url     : https://prove2.me/submissions/11fa0a91-7569-41fa-8758-097e044d0940

import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Definitions.hex_7c.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordMonicExtraction
import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Theorems.hex_2d.hex_c1.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_first_polynomial_degree_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.DegreeIdentityOfParts := Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion.first_polynomial_degree_of_parts
end Formalism.FourierDecayAlt.P
