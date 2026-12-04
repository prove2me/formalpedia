-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.avgCutoff_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:55:15.236747+00:00
-- url     : https://prove2.me/submissions/c5d2990d-2306-4067-baf8-fe8fa7565e0f

import Definitions.hex_56.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACAsm
import Definitions.hex_8b.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACBump
import Definitions.hex_bb.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInt
import Definitions.hex_43.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACHaarPos
import Definitions.hex_ff.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInv
import Definitions.hex_db.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExhAll
import Theorems.hex_9e.hex_13.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_bump_holds
import Theorems.hex_4d.hex_7d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_haar_positivity
import Theorems.hex_d4.hex_8e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_integrability_holds
import Theorems.hex_0d.hex_63.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_invariance_holds
import Theorems.hex_eb.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_avgCutoff_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution (h : ACSmooth) : Formalism.FourierDecayAlt.P.JFxI.AvgCutoff :=
  avgCutoff_of_parts averaging_bump_holds averaging_invariance_holds averaging_integrability_holds averaging_haar_positivity h
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
