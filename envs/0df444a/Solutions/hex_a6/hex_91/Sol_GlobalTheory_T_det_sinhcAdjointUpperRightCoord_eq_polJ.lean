-- Prove2me | solution 1 for GlobalTheory.T.det_sinhcAdjointUpperRightCoord_eq_polJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:48:13.466537+00:00
-- url     : https://prove2.me/submissions/31da505b-4d5f-4a7d-96fe-d177329c4c9b

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJ
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_fe.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJStatement
import Theorems.hex_30.hex_22.Thm_GlobalTheory_PolarU_det_sinhc_eq_polarJacobian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (Y : Mat p q), (∀ C : Fin p → Fin q → ℂ, sAd Y (pY C) = pY (sP Y C)) → LinearMap.det (sP Y) = polJ Y := by
  first | exact @GlobalTheory.PolarU.det_sinhc_eq_polarJacobian | exact GlobalTheory.PolarU.det_sinhc_eq_polarJacobian | (intros; apply GlobalTheory.PolarU.det_sinhc_eq_polarJacobian <;> assumption)
end _root_.GlobalTheory.T
