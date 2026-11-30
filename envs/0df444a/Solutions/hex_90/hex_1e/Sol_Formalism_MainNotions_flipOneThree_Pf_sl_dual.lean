-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sl_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:01.103759+00:00
-- url     : https://prove2.me/submissions/aa505216-0ad5-472d-b47e-4a30afc0d037

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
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
theorem _root_.solution (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (hOK : ∀ x, φK (algebraMap O₁ K₁ x) = algebraMap O₂ K₂ (φO x)) {M : Submodule O₁ V₁}
    {M' : Submodule O₂ V₂} (h : ∀ x, x ∈ M ↔ Ψ x ∈ M') {G : Module.Dual K₁ V₁}
    (hG : G ∈ Formalism.GradedWeylDivisibility.dualLat O₁ K₁ M) : dT φK Ψ hΨ G ∈ Formalism.GradedWeylDivisibility.dualLat O₂ K₂ M' := by
  intro v hv
  have h1 : Ψ.symm v ∈ M := (h _).2 (by rwa [AddEquiv.apply_symm_apply])
  obtain ⟨a, ha⟩ := hG _ h1
  exact ⟨φO a, by show _ = φK (G (Ψ.symm v)); rw [← ha, hOK]⟩
end Formalism.MainNotions.flipOneThree.Pf
