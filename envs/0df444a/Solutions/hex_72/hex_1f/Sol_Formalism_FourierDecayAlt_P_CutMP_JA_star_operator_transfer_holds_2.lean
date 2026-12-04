-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.star_operator_transfer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:03:12.213276+00:00
-- url     : https://prove2.me/submissions/3b612eaf-26a5-442b-b2b7-8d5662f998c8

import Definitions.hex_32.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpOfPair
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_47.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLAsm
import Definitions.hex_db.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExhAll
import Definitions.hex_06.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACSmooth
import Definitions.hex_9e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLLocal
import Definitions.hex_f4.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLJCommC
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
import Definitions.hex_ba.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp
import Theorems.hex_71.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_self_adjoint_pairing_list_holds
import Theorems.hex_a6.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jAStarOp_of_pairL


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
theorem _root_.solution : JAStarOp := jAStarOp_of_pairL self_adjoint_pairing_list_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
