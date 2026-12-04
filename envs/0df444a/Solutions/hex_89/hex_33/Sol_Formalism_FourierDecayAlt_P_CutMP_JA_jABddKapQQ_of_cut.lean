-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jABddKapQQ_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:22:34.106252+00:00
-- url     : https://prove2.me/submissions/34457015-d193-4ecf-856d-1b81c911d889

import Definitions.hex_80.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapAsm
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
import Definitions.hex_4e.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChainPf
import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP
import Definitions.hex_59.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapFinal
import Theorems.hex_af.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jABddKapQQ_of_leaves
import Theorems.hex_dc.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_typeProj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (hG : SSn.SSnGeom) (hPE : PRho.PRhoExists) (hGL : PRho.GaugeLines)
    (hDU : SSn.Rep.DatumUnit) (hNW : NrmWFacts) : JABddKapQQ :=
  jABddKapQQ_of_leaves hG (typeProj_of hPE hGL hDU hNW)
end Formalism.FourierDecayAlt.P.CutMP.JA
