-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_adjoint_right_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:48.364835+00:00
-- url     : https://prove2.me/submissions/01cb3995-9a3b-47b5-86ff-eb312adece0f

import Definitions.hex_56.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSNicePoly
import Definitions.hex_6a.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpRGrpFinal
import Theorems.hex_25.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSOpRvGrp_of_nice
import Theorems.hex_e6.hex_80.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_nice_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSOpRvGrp := rDSOpRvGrp_of_nice spectral_nice_polynomial
end Formalism.FourierDecayAlt.P.CutSE
