-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam.trans_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:35.054074+00:00
-- url     : https://prove2.me/submissions/8550382f-1ebc-4e61-baec-b0586938cba0

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_ea.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenFirstStatement
import Definitions.hex_98.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreCurveDegreeCompareStatement
import Definitions.hex_a6.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibrePowerFreeConjInjectiveStatement
import Definitions.hex_f9.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermBaseChangeStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_90.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreCurveGermPowers
import Theorems.hex_90.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_GermFam_mem_stdLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam
variable {Ω : Type} [Field Ω] {A : Subring Ω} {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam
theorem _root_.solution {T₀ T T' : ((Fin d → Ω) × (Fin d → Ω)) →ₗ[Ω] (Fin d → Ω) × (Fin d → Ω)}
    (he : T = T₀ ∘ₗ T') (h0 : Function.Injective T₀) (hl : stdLat A T₀ = stdLat A T)
    (y : (Fin d → Ω) × (Fin d → Ω)) (hy : ∀ i, y.1 i ∈ A ∧ y.2 i ∈ A) :
    ∀ i, (T' y).1 i ∈ A ∧ (T' y).2 i ∈ A := by
  have h1 : T y ∈ stdLat A T := Submodule.subset_span ⟨y, hy, rfl⟩
  rw [← hl] at h1
  obtain ⟨y₁, hy₁, e⟩ := mem_stdLat h1
  have h2 : T' y = y₁ := h0 (by rw [← e, he]; rfl)
  rwa [h2]
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam
