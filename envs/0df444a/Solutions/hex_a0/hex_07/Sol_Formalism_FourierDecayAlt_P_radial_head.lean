-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.radial_head
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:45.058093+00:00
-- url     : https://prove2.me/submissions/ec2daf1d-f0ee-450a-a1d7-e5ebe6041ed6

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
theorem solution : KB.RadHead := by
  exact radial_head_of_letter_and_head head_letter_identity head_germ_smooth_extension
