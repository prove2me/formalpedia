-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjoint_commutation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:17:04.044408+00:00
-- url     : https://prove2.me/submissions/43957c64-2d8e-4727-8861-f3aad8cbd19d

import Definitions.hex_64.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjFund
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_fd.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjInt
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Theorems.hex_80.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjComm_of_parts
import Theorems.hex_9f.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjoint_continuity_holds
import Theorems.hex_1e.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjoint_integral_identity_holds
import Theorems.hex_ce.hex_62.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_fundamental_domain_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
namespace Formalism.FourierDecayAlt.P.CutMP.JA.FFS
theorem _root_.solution : AdjComm := adjComm_of_parts fundamental_domain_group adjoint_continuity_holds adjoint_integral_identity_holds
end Formalism.FourierDecayAlt.P.CutMP.JA.FFS
