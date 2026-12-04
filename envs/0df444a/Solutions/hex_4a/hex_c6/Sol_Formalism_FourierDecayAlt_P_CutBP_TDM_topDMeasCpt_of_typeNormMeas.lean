-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TDM.topDMeasCpt_of_typeNormMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:28:55.143509+00:00
-- url     : https://prove2.me/submissions/3fb5ffc1-9ab5-407f-8d86-d1f2a6c38b4f

import Definitions.hex_72.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMSE
import Definitions.hex_b4.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMVV
import Definitions.hex_b6.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMDop
import Definitions.hex_9a.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMAll
import Theorems.hex_c8.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_diff_operator_in_class_CC
import Theorems.hex_ab.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_empty_list_measurability_holds
import Theorems.hex_f3.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_scalar_point_measurability_holds
import Theorems.hex_23.hex_79.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_topDMeasCpt_of_parts
import Theorems.hex_bc.hex_87.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_vector_positive_cone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TDM
namespace Formalism.FourierDecayAlt.P.CutBP.TDM
theorem _root_.solution (h : TypeNormMeas) : TopDMeasCpt :=
  topDMeasCpt_of_parts h vector_positive_cone diff_operator_in_class_CC scalar_point_measurability_holds empty_list_measurability_holds
end Formalism.FourierDecayAlt.P.CutBP.TDM
