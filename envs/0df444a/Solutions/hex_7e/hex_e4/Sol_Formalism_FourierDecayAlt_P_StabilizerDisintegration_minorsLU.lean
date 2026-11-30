-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.minorsLU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:00:53.855518+00:00
-- url     : https://prove2.me/submissions/2c887d7d-74bc-47c5-98d2-a5422546781d

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_1d.hex_91.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_minorsLU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration
theorem _root_.solution : MinorsLU := UC.minorsLU
end Formalism.FourierDecayAlt.P.StabilizerDisintegration
