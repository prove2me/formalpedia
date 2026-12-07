-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.side_zero_of_local_properness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:17.987499+00:00
-- url     : https://prove2.me/submissions/a6482ba6-2b6f-41c7-b25a-d96046d07dab

import Definitions.hex_66.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Side0PosOf
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
import Definitions.hex_7e.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
import Definitions.hex_cb.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SideZeroOfLocalProperness
import Theorems.hex_91.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutHB_pts
import Theorems.hex_7f.hex_66.Thm_Formalism_FourierDecayAlt_P_CutHB_side_zero_of_positive_and_zero
import Theorems.hex_83.hex_69.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_side0Zero_of
import Theorems.hex_4b.hex_8f.Thm_Formalism_FourierDecayAlt_P_letters_pass_partial_bessel
import Theorems.hex_4a.hex_6e.Thm_P2M_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_side0Pos_of___9dd1d0daa6d8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (hPr : ProperLeftVariablesDomain) : CutHB.Side0 :=
  CutHB.side_zero_of_positive_and_zero (side0Pos_of'' hPr) (side0Zero_of Formalism.FourierDecayAlt.P.letters_pass_partial_bessel hPr CutHB.pts)
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
