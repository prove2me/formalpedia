-- Prove2me | solution 1 for GroundTheory.LocalField.restrictAut_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:38.483065+00:00
-- url     : https://prove2.me/submissions/6c7861bd-df54-4d70-88b8-e2ddbbe7e774

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution {E : IntermediateField K Ω} [Normal K E] (σ : E ≃ₐ[K] E) :
    restrictAut le_rfl σ = σ :=
  AlgEquiv.ext fun x => Subtype.ext (by rw [restrictAut_apply])
end GroundTheory.LocalField
