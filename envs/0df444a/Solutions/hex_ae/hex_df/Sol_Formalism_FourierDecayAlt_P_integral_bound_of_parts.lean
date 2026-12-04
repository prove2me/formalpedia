-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.integral_bound_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:34.501438+00:00
-- url     : https://prove2.me/submissions/24cb15eb-99fa-44ad-93bd-39d95ec0bc95

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_49.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocTendsto
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Theorems.hex_59.hex_e2.Thm_Formalism_FourierDecayAlt_P_PBASM_intBOfParts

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
theorem _root_.solution : PBASM.IntBOfParts := PBASM.intBOfParts
end Formalism.FourierDecayAlt.P
