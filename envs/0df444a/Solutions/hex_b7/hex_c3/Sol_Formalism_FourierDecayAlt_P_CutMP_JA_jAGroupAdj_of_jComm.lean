-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jAGroupAdj_of_jComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:02:53.14926+00:00
-- url     : https://prove2.me/submissions/89135e14-19a6-4d6e-926c-979797a8407b

import Definitions.hex_4e.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjPair
import Definitions.hex_51.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGACutGraded
import Definitions.hex_8d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdj
import Theorems.hex_04.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_graded_truncation_action_holds
import Theorems.hex_0b.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_group_action_pairing_holds
import Theorems.hex_4c.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_jAGroupAdj_of_leaves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (h : GA.GAJComm) : JAGroupAdj :=
  GA.jAGroupAdj_of_leaves GA.graded_truncation_action_holds h GA.group_action_pairing_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
