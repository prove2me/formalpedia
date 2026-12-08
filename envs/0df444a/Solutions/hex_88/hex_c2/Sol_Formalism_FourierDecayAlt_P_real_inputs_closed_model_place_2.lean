-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.real_inputs_closed_model_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:19:16.815533+00:00
-- url     : https://prove2.me/submissions/bb387f79-a3e0-4b79-a510-97f5ca4395a5

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_da.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationScaledIdealMemIff
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Theorems.hex_8d.hex_c6.Thm_Formalism_FourierDecayAlt_P_jct_modelPlaceBuilt2_of
import Theorems.hex_db.hex_b5.Thm_Formalism_FourierDecayAlt_P_real_inputs_closed_model_place_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField MeasureTheory Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : KB.RealInputsClosedLeadingForm := by
  intro hPA hRMF hPD hFS hMA hMu hLEM hLA hSL hMP hTP hBB
  exact real_inputs_closed_model_place_two hPA hRMF hPD hFS hMA hMu hLEM hLA hSL (jct_modelPlaceBuilt2_of hMP) hTP hBB
end Formalism.FourierDecayAlt.P
