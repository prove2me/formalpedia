-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.lift_local_positive_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:07:39.189185+00:00
-- url     : https://prove2.me/submissions/c604e1f3-e1bb-43d9-af63-ad75dbe362c2

import Definitions.hex_0d.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalPositiveCompactSupport
import Definitions.hex_13.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalBuiltPlaces
import Definitions.hex_3e.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalPositiveCompactSupport
import Theorems.hex_05.hex_d8.Thm_Formalism_FourierDecayAlt_P_lift_local_compact_support_route
import Theorems.hex_0a.hex_ed.Thm_Formalism_FourierDecayAlt_P_module_form_pos_compact_support
import Theorems.hex_50.hex_4a.Thm_Formalism_FourierDecayAlt_P_size_standard_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBL.LiftLocBPCpt := fun hA hDL =>
  Formalism.FourierDecayAlt.P.lift_local_compact_support_route hA Formalism.FourierDecayAlt.P.size_standard_compact hDL Formalism.FourierDecayAlt.P.module_form_pos_compact_support
end Formalism.FourierDecayAlt.P
