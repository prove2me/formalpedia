-- Prove2me | solution 1 for PositivityTheory.RgFd.coefPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:55:03.665158+00:00
-- url     : https://prove2.me/submissions/8fcbdac3-b8ed-4f6e-8a0f-81a066d35bd1

import Definitions.hex_36.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkModel
import Definitions.hex_e8.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkTwist
import Definitions.hex_8a.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CoefPow
import Theorems.hex_64.hex_83.Thm_PositivityTheory_RgFd_CkM_ckModel
import Theorems.hex_23.hex_d6.Thm_PositivityTheory_RgFd_ckTwist
import Theorems.hex_84.hex_4e.Thm_PositivityTheory_RgFd_coefPow_of
import Theorems.hex_e0.hex_83.Thm_PositivityTheory_RgFd_model_functions_multiply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgFd
namespace PositivityTheory.RgFd
theorem _root_.solution : CoefPow := coefPow_of CkM.ckModel ckTwist model_functions_multiply
end PositivityTheory.RgFd
