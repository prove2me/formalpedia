-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.residue_operator_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:52:32.322674+00:00
-- url     : https://prove2.me/submissions/b050fbb6-3c9f-48cb-879e-aacd8858939f

import Definitions.hex_91.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRAsm
import Definitions.hex_4c.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepB
import Definitions.hex_cc.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQHatQQ
import Definitions.hex_ab.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAAll
import Definitions.hex_f9.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatNodes
import Definitions.hex_54.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatLagrange
import Definitions.hex_69.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MirrorResidueSplittingHolds
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Theorems.hex_ed.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_jDOpR_of_vStepB
import Theorems.hex_f1.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_mirror_residue_second_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : JDOpR := jDOpR_of_vStepB mirror_residue_second_move
end Formalism.FourierDecayAlt.P.CutMP
