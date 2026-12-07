-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutHL.head_letter_of_minus_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:16:14.231262+00:00
-- url     : https://prove2.me/submissions/41f1c7ad-c0d4-4998-9615-3521da4f89d5

import Definitions.hex_bb.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadLetterOfMinusPos
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
import Definitions.hex_be.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFinal
import Theorems.hex_ba.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutHL_headLetter_of_minusPos
import Theorems.hex_f5.hex_05.Thm_Formalism_FourierDecayAlt_P_minus_positive_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution : LevelPointCoordinates.HeadLetter :=
  headLetter_of_minusPos Formalism.FourierDecayAlt.P.minus_positive_of_parts
end Formalism.FourierDecayAlt.P.CutHL
