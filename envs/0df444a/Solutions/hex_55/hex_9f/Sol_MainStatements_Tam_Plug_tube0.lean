-- Prove2me | solution 1 for MainStatements.Tam.Plug.tube0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:38:11.912201+00:00
-- url     : https://prove2.me/submissions/3d8fbaff-45b0-4e99-88b6-374493662768

import Definitions.hex_5f.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_FrameCovolume_CovolFrame
import Definitions.hex_cb.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_Tube0
import Theorems.hex_e0.hex_e2.Thm_Formalism_FourierDecayAlt_P_A6x7_tube
import Theorems.hex_e1.hex_4a.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_tube
import Theorems.hex_94.hex_e9.Thm_MainStatements_Tam_tube


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace MainStatements.Tam.Plug
theorem _root_.solution : MainStatements.Tam.VolSt → MainStatements.Tam.StabSt → MainStatements.Tam.IdxSt → MainStatements.Tam.TubeSt := MainStatements.Tam.tube
end MainStatements.Tam.Plug
