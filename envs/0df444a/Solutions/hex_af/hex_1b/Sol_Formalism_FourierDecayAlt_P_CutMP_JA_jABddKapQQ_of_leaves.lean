-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jABddKapQQ_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:08:43.983739+00:00
-- url     : https://prove2.me/submissions/7c9c72e0-a5f1-447e-9ad8-3490967c15f0

import Definitions.hex_80.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapAsm
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
import Definitions.hex_4e.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChainPf
import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP
import Definitions.hex_59.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapFinal
import Theorems.hex_b3.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datum_bound_holds
import Theorems.hex_fa.hex_80.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jABddKapQQ_of_typeProj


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
theorem _root_.solution (hG : SSn.SSnGeom) (hP : TypeProj) : JABddKapQQ :=
  jABddKapQQ_of_typeProj datum_bound_holds hG hP
end Formalism.FourierDecayAlt.P.CutMP.JA
