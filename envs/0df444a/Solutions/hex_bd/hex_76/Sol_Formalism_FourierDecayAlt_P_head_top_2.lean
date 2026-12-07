-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.head_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:44.249567+00:00
-- url     : https://prove2.me/submissions/64c7b3c3-37cb-4d46-8235-9933775d20e3

import Definitions.hex_2d.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOfMkTop
import Definitions.hex_da.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Theorems.hex_26.hex_31.Thm_Formalism_FourierDecayAlt_P_pb_headTop_of_mkTop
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
theorem _root_.solution : KB.HeadTop := pb_headTop_of_mkTop top_truncation_of_averages
end Formalism.FourierDecayAlt.P
