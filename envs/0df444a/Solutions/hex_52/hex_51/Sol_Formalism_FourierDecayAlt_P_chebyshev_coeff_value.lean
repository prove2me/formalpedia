-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.chebyshev_coeff_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:37:04.56679+00:00
-- url     : https://prove2.me/submissions/5cfcbd51-2d32-42c2-918e-e2d1db1148ec

import Definitions.hex_2f.hex_45.Def_Formalism_HermitianCurvature_LevelRecursionCondNeeded
import Definitions.hex_0d.hex_b9.Def_Formalism_LatticeRigidity_HeightMinimum_ChebyshevLeadingCoeffHolds
import Mathlib
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Theorems.hex_ea.hex_75.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_coValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.F7.ChebCoValue := ChebyshevExtremalPolynomials.coValue
end Formalism.FourierDecayAlt.P
