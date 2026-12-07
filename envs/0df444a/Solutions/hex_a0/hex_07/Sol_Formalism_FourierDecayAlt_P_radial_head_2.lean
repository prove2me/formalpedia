-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.radial_head
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:32.460491+00:00
-- url     : https://prove2.me/submissions/882451a1-9afe-43ae-bfa7-f453a3b5a057

import Definitions.hex_ed.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SideOnePositive
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
import Definitions.hex_9b.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBFinal
import Definitions.hex_a7.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJacquetOfLetterAndHead
import Definitions.hex_be.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFinal
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Theorems.hex_11.hex_3a.Thm_Formalism_FourierDecayAlt_P_head_germ_smooth_extension
import Theorems.hex_f7.hex_9e.Thm_Formalism_FourierDecayAlt_P_head_letter_identity
import Theorems.hex_35.hex_02.Thm_Formalism_FourierDecayAlt_P_radial_head_of_letter_and_head


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : KB.RadHead := radial_head_of_letter_and_head head_letter_identity head_germ_smooth_extension
end Formalism.FourierDecayAlt.P
