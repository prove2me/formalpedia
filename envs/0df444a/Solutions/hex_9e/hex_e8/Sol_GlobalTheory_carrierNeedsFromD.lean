-- Prove2me | solution 1 for GlobalTheory.carrierNeedsFromD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:51:46.101283+00:00
-- url     : https://prove2.me/submissions/ce37c3e3-f361-4b5d-8a5d-04fcc252f5a7

import Mathlib
import Definitions.hex_69.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopFinal
import Definitions.hex_c9.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothAtBuiltPlace
import Definitions.hex_5a.hex_56.Def_Formalism_HermitianCurvature_JcRadialModuleFormOfParts
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CarrierNeedsFromD
import Theorems.hex_79.hex_b9.Thm_Formalism_FourierDecayAlt_Final_pb_builtBounds2Cpt
import Theorems.hex_5f.hex_19.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_model_place_built_holds
import Theorems.hex_d8.hex_11.Thm_Formalism_FourierDecayAlt_P_CutSE_actual_compact_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    Formalism.FourierDecayAlt.P5.ThmPActualCpt ∧ Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 ∧ Formalism.FourierDecayAlt.KB.BuiltBounds2Cpt :=
  ⟨Formalism.FourierDecayAlt.P.CutSE.actual_compact_theorem, Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.model_place_built_holds,
    Formalism.FourierDecayAlt.Final.pb_builtBounds2Cpt⟩
end GlobalTheory
