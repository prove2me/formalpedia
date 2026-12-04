-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.local_adjoint_transfer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:09:18.729629+00:00
-- url     : https://prove2.me/submissions/6d5558da-d20f-4b46-88a1-c11314cd5fe9

import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_fb.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdjProof
import Definitions.hex_c7.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocDone
import Definitions.hex_76.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjJComm
import Definitions.hex_8d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdj
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_e6.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAdjDone
import Theorems.hex_76.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjoint_commutation_holds
import Theorems.hex_4e.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jALocAdj_of_adjComm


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
theorem _root_.solution : JALocAdj := jALocAdj_of_adjComm FFS.adjoint_commutation_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
