-- Prove2me | solution 1 for GroundTheory.LocalField.lowerIndex_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T06:14:20.468815+00:00
-- url     : https://prove2.me/submissions/03f83956-49a3-4b69-9874-b665747f7cb2

import Mathlib
import Definitions.hex_fa.hex_1f.Def_GroundTheory_LocalFields_Ramification
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_42.hex_18.Def_GroundTheory_LocalFields_Unramified
import Definitions.hex_0f.hex_cb.Def_GroundTheory_LocalFields_LowerIndex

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
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing IsDiscreteValuationRing Polynomial
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {K L}
namespace GroundTheory.LocalField
theorem _root_.solution (σ : L ≃ₐ[K] L) (x : 𝒪[L]) :
    lowerIndex K L σ ≤ addVal 𝒪[L] (integerAlgEquiv K L σ x - x) :=
  iInf_le _ x
end GroundTheory.LocalField
