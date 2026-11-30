-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeBasic.labelHom_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:11:04.856339+00:00
-- url     : https://prove2.me/submissions/1c3c3459-c518-4f8a-a926-eaee037778cd

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Theorems.hex_03.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_rt0_ne_zero
import Theorems.hex_be.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_rt0_conj_neg_ne_zero
import Theorems.hex_58.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_embed_rt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeBasic
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.HodgeBasic
theorem _root_.solution (H : Host E) : Function.Bijective (labelHom H) := by
  have hval : ∀ τ : CMType H, ComplexEmbedding.conjugate τ.1 (H.rt : E) = -H.rt0 := fun τ => by
    rw [ComplexEmbedding.conjugate_coe_eq, τ.2, rt0_conj_neg_ne_zero]
  have hne : H.rt0 ≠ -H.rt0 := fun h => rt0_ne_zero H (self_eq_neg.1 h)
  constructor
  · rintro (τ | τ) (τ' | τ') h
    · exact congrArg _ (Subtype.ext h)
    · exact absurd (by simpa [labelHom, τ.2, hval τ'] using congrArg (· (H.rt : E)) h) hne
    · exact absurd (by simpa [labelHom, τ'.2, hval τ] using (congrArg (· (H.rt : E)) h).symm) hne
    · exact congrArg _ (Subtype.ext (star_injective h))
  · intro σ
    rcases embed_rt H σ with h | h
    · exact ⟨.inl ⟨σ, h⟩, rfl⟩
    · refine ⟨.inr ⟨ComplexEmbedding.conjugate σ, ?_⟩, ?_⟩
      · rw [ComplexEmbedding.conjugate_coe_eq, h, map_neg, rt0_conj_neg_ne_zero, neg_neg]
      · exact star_star σ
end GlobalTheory.CompanionTheory.Ar.HodgeBasic
