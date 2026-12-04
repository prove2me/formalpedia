-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.good_transfer_leaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:58:35.845792+00:00
-- url     : https://prove2.me/submissions/8e21e368-d2bf-4a7d-8546-5b36041703ee

import Definitions.hex_23.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFP
import Definitions.hex_4f.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodAlt
import Definitions.hex_29.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameParameterRegularity
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_good_alt_bis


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
theorem _root_.solution : CutFP.GoodTLeaf :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hOm hS X Y a b => ParameterFamilyAlgebra.good_alt_bis hOm hS X Y a b
end Formalism.FourierDecayAlt.P
