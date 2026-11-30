-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_polynomial_third_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:16:36.063524+00:00
-- url     : https://prove2.me/submissions/432428ce-675b-4133-9f34-d01dcdd97c20

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_5f.hex_a5.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_p1c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.NormaliserLowerBound := Formalism.FourierDecayAlt.P.WordNormLpLemmas.p1c
end Formalism.FourierDecayAlt.P
