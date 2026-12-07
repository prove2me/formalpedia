-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.built_bounds_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:23:04.614782+00:00
-- url     : https://prove2.me/submissions/c89b0ac7-181e-428b-af1e-923f3a290b48

import Definitions.hex_78.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbBuiltBounds2CptOfMkTop
import Definitions.hex_da.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
import Definitions.hex_3a.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompact
import Theorems.hex_4c.hex_d6.Thm_Formalism_FourierDecayAlt_P_pb_builtBounds2Cpt_of_mkTop
import Theorems.hex_be.hex_a2.Thm_Formalism_FourierDecayAlt_P_top_truncation_of_averages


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
theorem _root_.solution : Formalism.FourierDecayAlt.KB.BuiltBounds2Cpt := pb_builtBounds2Cpt_of_mkTop top_truncation_of_averages
end Formalism.FourierDecayAlt.P
