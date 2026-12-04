-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jDecayTrQQ_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:47:41.372322+00:00
-- url     : https://prove2.me/submissions/e99783b6-0eb9-4c31-9d2e-6eacad87d3dd

import Definitions.hex_59.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDQQ
import Definitions.hex_f8.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQAsm
import Definitions.hex_98.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDQQAsm
import Theorems.hex_a2.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_jDecayTrQQd_of_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (h2 : JDHatOpQQ) : JDecayTrQQ := jDecayTrQQd_of_open h2
end Formalism.FourierDecayAlt.P.CutMP
