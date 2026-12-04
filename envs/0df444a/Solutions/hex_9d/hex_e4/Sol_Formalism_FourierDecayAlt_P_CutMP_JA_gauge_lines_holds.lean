-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.gauge_lines_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:54.540373+00:00
-- url     : https://prove2.me/submissions/32c86641-6afa-41e3-9fbe-699deacde407

import Definitions.hex_2e.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesAsm
import Definitions.hex_27.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesLeft
import Definitions.hex_38.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesRight
import Definitions.hex_6c.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLines
import Theorems.hex_a8.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRho_GL_gaugeLines_of_cut
import Theorems.hex_89.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRho_GL_gauge_left_line_holds
import Theorems.hex_9f.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRho_GL_gauge_right_line_holds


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
theorem _root_.solution : PRho.GaugeLines :=
  PRho.GL.gaugeLines_of_cut PRho.GL.gauge_right_line_holds PRho.GL.gauge_left_line_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
