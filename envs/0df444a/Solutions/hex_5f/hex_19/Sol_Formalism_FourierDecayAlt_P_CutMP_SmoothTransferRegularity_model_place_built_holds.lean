-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.model_place_built_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:46:08.085534+00:00
-- url     : https://prove2.me/submissions/5b543882-d1fb-45c9-b97c-caea3d9ef202

import Definitions.hex_6b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfCapJoints
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Definitions.hex_c9.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothAtBuiltPlace
import Theorems.hex_c3.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_chart_equations_holds
import Theorems.hex_42.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_chartEqs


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
theorem _root_.solution : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := modelPlaceBuilt2_of_chartEqs chart_equations_holds
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
