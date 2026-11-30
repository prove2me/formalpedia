-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_polynomial_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:45:46.811384+00:00
-- url     : https://prove2.me/submissions/6366892b-775f-4407-9d09-33b850042ac4

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_1e.hex_7b.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_first_polynomial_theorem_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.PlaneWaveBoundAllPlaces := Formalism.FourierDecayAlt.P.WordNormLpLemmas.first_polynomial_theorem_alt
end Formalism.FourierDecayAlt.P
