-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_mem_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:41.433059+00:00
-- url     : https://prove2.me/submissions/6c0796fe-1c83-4b66-8291-0fc0bb12aa99

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
  [IsScalarTower O Kf V₁] [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [IsScalarTower O Kf V₂] [AddCommGroup V]
  [Module Kf V] [Module O V] [IsScalarTower O Kf V]
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {c : Kf} (hc : c ≠ 0) {M : Submodule O V} {x : V} : x ∈ scale c M ↔ c⁻¹ • x ∈ M := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show c⁻¹ • (c • y) ∈ M
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro h
    refine ⟨c⁻¹ • x, h, ?_⟩
    show c • (c⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
end Formalism.MainNotions.flipOneThree.Pf
