-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.side_one_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:19.06997+00:00
-- url     : https://prove2.me/submissions/af742e10-1146-4733-aa64-f781bd077bee

import Definitions.hex_59.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Side1PosOf
import Definitions.hex_c8.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothTruncationInduction
import Definitions.hex_ad.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LettersPassPartialBessel
import Definitions.hex_66.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Side0PosOf
import Definitions.hex_ed.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SideOnePositive
import Theorems.hex_9e.hex_a9.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_side1Pos_of
import Theorems.hex_4b.hex_8f.Thm_Formalism_FourierDecayAlt_P_letters_pass_partial_bessel
import Theorems.hex_e7.hex_40.Thm_Formalism_FourierDecayAlt_P_proper_left_variables_domain
import Theorems.hex_bc.hex_6b.Thm_Formalism_FourierDecayAlt_P_smooth_truncation_exists
import Theorems.hex_01.hex_c6.Thm_Formalism_FourierDecayAlt_P_smooth_truncation_induction
import Theorems.hex_4a.hex_6e.Thm_P2M_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_side0Pos_of___9dd1d0daa6d8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : CutHB.Side1Pos :=
  LevelPointCoordinates.side1Pos_of smooth_truncation_induction smooth_truncation_exists (SliceIntegralLemmas.side0Pos_of'' proper_left_variables_domain)
    letters_pass_partial_bessel proper_left_variables_domain
end Formalism.FourierDecayAlt.P
