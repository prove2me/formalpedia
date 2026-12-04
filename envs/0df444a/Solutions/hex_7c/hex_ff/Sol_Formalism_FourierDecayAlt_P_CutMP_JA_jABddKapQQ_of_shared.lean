-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jABddKapQQ_of_shared
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:29:55.499609+00:00
-- url     : https://prove2.me/submissions/8084ddcd-937e-47f5-b5fc-d017287bff98

import Definitions.hex_59.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapFinal
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_17.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapShared
import Theorems.hex_89.hex_33.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jABddKapQQ_of_cut
import Theorems.hex_cc.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_weighted_norm_facts_hold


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
theorem _root_.solution (hG : SSn.SSnGeom) (hPE : PRho.PRhoExists) (hGL : PRho.GaugeLines)
    (hDU : SSn.Rep.DatumUnit) : JABddKapQQ :=
  jABddKapQQ_of_cut hG hPE hGL hDU weighted_norm_facts_hold
end Formalism.FourierDecayAlt.P.CutMP.JA
