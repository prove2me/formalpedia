-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.smooth_truncation_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:11:34.311567+00:00
-- url     : https://prove2.me/submissions/b182c39b-0dd5-4867-a387-e27015e5646b

import Definitions.hex_12.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBCutOff
import Definitions.hex_f4.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetLowW
import Definitions.hex_c8.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothTruncationInduction
import Theorems.hex_86.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutHB_truncation_off_exists_formula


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
theorem _root_.solution : Formalism.FourierDecayAlt.P.LevelPointCoordinates.CutOffExists := by
  intro Wp Wq _ _ _ _ _ _ P p F j hj w h hh hF _ t ht e
  exact Formalism.FourierDecayAlt.P.CutHB.truncation_off_exists_formula Wp Wq P p F j hj w h hh hF t ht e
end Formalism.FourierDecayAlt.P
