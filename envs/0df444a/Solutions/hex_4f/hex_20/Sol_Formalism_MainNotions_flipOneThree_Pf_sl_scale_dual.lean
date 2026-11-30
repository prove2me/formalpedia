-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sl_scale_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:37:30.927965+00:00
-- url     : https://prove2.me/submissions/df88ee7e-0a59-4db0-a70c-df9f523c85f3

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
import Theorems.hex_9e.hex_e9.Thm_Formalism_MainNotions_flipOneThree_Pf_dT_smul
import Theorems.hex_90.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_sl_dual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O₁ K₁ V₁ O₂ K₂ V₂ : Type*} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Module O₁ V₁] [IsScalarTower O₁ K₁ V₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Module O₂ V₂] [IsScalarTower O₂ K₂ V₂] (φO : O₁ ≃+* O₂) (φK : K₁ ≃+* K₂) (Ψ : V₁ ≃+ V₂)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (hOK : ∀ x, φK (algebraMap O₁ K₁ x) = algebraMap O₂ K₂ (φO x)) (c : K₁)
    {M : Submodule O₁ V₁} {M' : Submodule O₂ V₂} (h : ∀ x, x ∈ M ↔ Ψ x ∈ M') {G : Module.Dual K₁ V₁}
    (hG : G ∈ scale c (Formalism.GradedWeylDivisibility.dualLat O₁ K₁ M)) :
    dT φK Ψ hΨ G ∈ scale (φK c) (Formalism.GradedWeylDivisibility.dualLat O₂ K₂ M') := by
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  exact ⟨dT φK Ψ hΨ G₀, sl_dual φO φK Ψ hΨ hOK h hG₀, (dT_smul φK Ψ hΨ c G₀).symm⟩
end Formalism.MainNotions.flipOneThree.Pf
