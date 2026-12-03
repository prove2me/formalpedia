-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.m_shape_of_l_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:03:25.226688+00:00
-- url     : https://prove2.me/submissions/0f9269d1-4fad-4d7c-be99-bbcfb0b728b3

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_a3.hex_d5.Thm_Formalism_FourierDecayAlt_P_TLA_M2_mShape_of
import Theorems.hex_e6.hex_31.Thm_Formalism_FourierDecayAlt_P_l_shape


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
theorem _root_.solution : Formalism.FourierDecayAlt.TL.MShape := TLA.M2.mShape_of l_shape
end Formalism.FourierDecayAlt.P
