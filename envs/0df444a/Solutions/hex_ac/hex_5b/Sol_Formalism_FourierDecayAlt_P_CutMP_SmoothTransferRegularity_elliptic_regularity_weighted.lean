-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.elliptic_regularity_weighted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:26:21.12164+00:00
-- url     : https://prove2.me/submissions/318a891a-d44d-445c-857f-8d7483e60b1a

import Definitions.hex_04.hex_05.Def_Formalism_UnipotentAdelicQuotients_EllRegCheck
import Definitions.hex_bb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegBridge
import Definitions.hex_b2.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegW
import Theorems.hex_a3.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_elliptic_regularity_transfer_holds
import Theorems.hex_38.hex_88.Thm_ZetaZeros_D_EllReg_elliptic_regularity_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : EllRegW := elliptic_regularity_transfer_holds ZetaZeros.D.EllReg.elliptic_regularity_of_parts
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
