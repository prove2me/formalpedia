-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_polynomial_degree_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:24:23.386349+00:00
-- url     : https://prove2.me/submissions/0acc199c-b1c5-4d4c-b38d-d0ad138f60ae

import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Definitions.hex_7c.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordMonicExtraction
import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Theorems.hex_6c.hex_4b.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_first_polynomial_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.GridDegreeIdentity := Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion.first_polynomial_degree
end Formalism.FourierDecayAlt.P
