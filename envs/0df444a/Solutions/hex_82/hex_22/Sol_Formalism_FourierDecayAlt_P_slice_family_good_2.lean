-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.slice_family_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:07:55.886981+00:00
-- url     : https://prove2.me/submissions/3b32f88e-b993-4840-9a0d-c03830bf9570

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_3f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGAsm
import Definitions.hex_6a.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGGfStep
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
import Definitions.hex_79.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGParamSmooth
import Definitions.hex_68.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
import Definitions.hex_8a.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSliceFamGood
import Theorems.hex_bc.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_gram_function_induction
import Theorems.hex_83.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_parameter_smooth
import Theorems.hex_83.hex_46.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_point_smooth
import Theorems.hex_3f.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_radial_proper
import Theorems.hex_45.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutSH_cutSH_sliceFamGood_of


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
theorem _root_.solution : CutSH.SliceFamGood :=
  CutSH.cutSH_sliceFamGood_of CutSH.SFG.gram_function_induction CutSH.SFG.radial_proper
    CutSH.SFG.parameter_smooth CutSH.SFG.point_smooth
end Formalism.FourierDecayAlt.P
