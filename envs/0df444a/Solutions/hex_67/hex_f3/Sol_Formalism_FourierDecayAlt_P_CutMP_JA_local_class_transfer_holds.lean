-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.local_class_transfer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:50:44.486086+00:00
-- url     : https://prove2.me/submissions/5f58ed69-adba-4d80-8eef-9fca76a124e9

import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_fb.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdjProof
import Definitions.hex_c7.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocDone
import Definitions.hex_76.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjJComm
import Definitions.hex_8d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdj
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_e6.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAdjDone
import Theorems.hex_a1.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_adjoint_transfer_holds
import Theorems.hex_83.hex_58.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jALocCC_of_op
import Theorems.hex_0b.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_operator_transfer_holds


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
theorem _root_.solution : JALocCC := jALocCC_of_op local_operator_transfer_holds local_adjoint_transfer_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
