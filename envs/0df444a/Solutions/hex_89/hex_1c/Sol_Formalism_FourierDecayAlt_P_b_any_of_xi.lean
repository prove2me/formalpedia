-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.b_any_of_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:06:34.772436+00:00
-- url     : https://prove2.me/submissions/498c9a96-13b7-43d2-b9a2-7afc5a0c0c3f

import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Theorems.hex_25.hex_3f.Thm_Formalism_FourierDecayAlt_P_BXiAsm_any_of
import Theorems.hex_15.hex_79.Thm_Formalism_FourierDecayAlt_P_exists_auxiliary_xi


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
theorem _root_.solution : Formalism.FourierDecayAlt.B2.LemmaBAny := Formalism.FourierDecayAlt.P.BXiAsm.any_of exists_auxiliary_xi
end Formalism.FourierDecayAlt.P
