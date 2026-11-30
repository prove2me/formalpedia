-- Prove2me | solution 1 for GroundTheory.LocalField.restrictAut_restrictAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:23:05.109827+00:00
-- url     : https://prove2.me/submissions/70609306-a909-475f-bf25-27fa3bf41b6b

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
theorem _root_.solution {E F G : IntermediateField K Ω} (h₁ : F ≤ E) (h₂ : G ≤ F)
    [Normal K F] [Normal K G] (σ : E ≃ₐ[K] E) :
    restrictAut h₂ (restrictAut h₁ σ) = restrictAut (h₂.trans h₁) σ :=
  AlgEquiv.ext fun x => Subtype.ext (by
    rw [restrictAut_apply, restrictAut_apply, restrictAut_apply])
end GroundTheory.LocalField
