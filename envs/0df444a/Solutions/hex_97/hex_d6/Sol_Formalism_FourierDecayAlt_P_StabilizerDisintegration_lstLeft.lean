-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.lstLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:30:02.666354+00:00
-- url     : https://prove2.me/submissions/4f85c2ca-3584-4361-9fac-5c80a5dd1d6f

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_be.hex_93.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_lstLeft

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
theorem _root_.solution : LstLeft := UC.lstLeft
end Formalism.FourierDecayAlt.P.StabilizerDisintegration
