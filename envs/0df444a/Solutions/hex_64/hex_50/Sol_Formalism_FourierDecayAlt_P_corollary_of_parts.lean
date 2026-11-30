-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.corollary_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:20:05.822848+00:00
-- url     : https://prove2.me/submissions/789d9e16-30f2-463d-8d5d-ac309f60b04d

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_91.hex_87.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_first_polynomial_corollary_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.SmallParameterBoundOfParts := Formalism.FourierDecayAlt.P.WordNormLpLemmas.first_polynomial_corollary_of_parts
end Formalism.FourierDecayAlt.P
