-- Prove2me | solution 1 for GroundTheory.Global.isConj_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:49.423268+00:00
-- url     : https://prove2.me/submissions/c94c3b7d-fc0a-48de-91b1-d4950bd3e47a

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution {φ : L →+* ℂ} {σ : L ≃ₐ[K] L} :
    IsConj φ σ ↔ ∀ x, φ (σ x) = star (φ x) :=
  ⟨fun h ↦ h.eq, fun h ↦ RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, conjugate_coe_eq, starRingEnd_apply]
    exact (h x).symm⟩
end GroundTheory.Global
