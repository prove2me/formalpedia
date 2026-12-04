-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jALocCC_of_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:44:01.637731+00:00
-- url     : https://prove2.me/submissions/bbad15d8-583f-4bf3-a48c-f42bda121880

import Definitions.hex_1f.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocPhi
import Definitions.hex_2a.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAdd
import Definitions.hex_42.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalSquareIntegrableTransfer
import Definitions.hex_c7.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocDone
import Theorems.hex_00.hex_58.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jALocCC_of_leaves
import Theorems.hex_b1.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_additivity_transfer
import Theorems.hex_c0.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_phi_transfer_holds
import Theorems.hex_ce.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_square_integrable_transfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (h2 : JALocOp) (h3 : JALocAdj) : JALocCC :=
  jALocCC_of_leaves h2 h3 local_phi_transfer_holds local_additivity_transfer local_square_integrable_transfer
end Formalism.FourierDecayAlt.P.CutMP.JA
