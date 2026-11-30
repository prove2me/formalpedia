-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.inverse_alpha_positive_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:15:45.29754+00:00
-- url     : https://prove2.me/submissions/bb22880b-72bc-48a0-bec0-f085634a9427

import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Definitions.hex_d2.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
import Definitions.hex_4a.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigAP
import Theorems.hex_5f.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_det_inverse_product_block
import Theorems.hex_0f.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_inverse_product_block_zero
import Theorems.hex_2f.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_zeta_fix
import Theorems.hex_3a.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_usage__d16181647f81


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
theorem _root_.solution : RInvAlphaP := by
  intro k r z' w m hz' hw hm M _ _ X
  exact InvEig.usage₅ hz' ((m * w)⁻¹) (InvEigA.inverse_product_block_zero hw hm) (InvEigA.det_inverse_product_block hw hm)
    (InvEigA.zeta_fix hz' hw hm) M X
end Formalism.FourierDecayAlt.P.CutMP
