-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsField.exists_ideal_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:07:34.653533+00:00
-- url     : https://prove2.me/submissions/bc2a05a6-dcd8-48a6-91fc-9a9f06260145

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
namespace GlobalTheory.CompanionTheory.Ar.TsField
theorem _root_.solution {S : Scheme.{0}} {Y : Over S} [IsSeparated Y.hom] {R : Type} [CommRing R]
    {c : Sp R ⟶ S} (f g : Over.mk c ⟶ Y) :
    ∃ J : Ideal R, ∀ (A : Type) [CommRing A] (ρ : R →+* A),
      spMap ρ ≫ f.left = spMap ρ ≫ g.left ↔ J ≤ RingHom.ker ρ := by
  haveI hcl : IsClosedImmersion (equalizer.ι f g).left := isClosedImmersion_equalizer_ι_left _ _
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1 hcl
  have hcond : (equalizer.ι f g).left ≫ f.left = (equalizer.ι f g).left ≫ g.left := by
    rw [← Over.comp_left, ← Over.comp_left, equalizer.condition]
  refine ⟨I, fun A _ ρ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · let i : Over.mk (spMap ρ ≫ c) ⟶ Over.mk c := Over.homMk (spMap ρ)
    have hi : i ≫ f = i ≫ g := by
      ext1
      exact h
    let l := equalizer.lift i hi
    have h1 : spMap ρ = l.left ≫ (equalizer.ι f g).left := by
      rw [← Over.comp_left, equalizer.lift_ι]; rfl
    rw [he] at h1
    let σ := Spec.preimage (l.left ≫ e.hom)
    have h2 : spMap ρ = Spec.map σ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
      rw [Spec.map_preimage, Category.assoc]
      exact h1
    rw [← Spec.map_comp] at h2
    have h3 := Spec.map_injective h2
    intro x hx
    have h4 : ρ x = σ.hom (Ideal.Quotient.mk I x) := by
      have := congrArg (fun q => q.hom x) h3
      simpa using this
    rw [RingHom.mem_ker, h4, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  · let q : (R ⧸ I) →+* A := Ideal.Quotient.lift I ρ (fun a ha => h ha)
    have hq : CommRingCat.ofHom ρ =
        CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ CommRingCat.ofHom q := by
      ext x
      exact (Ideal.Quotient.lift_mk I ρ (fun a ha => h ha)).symm
    have h1 : spMap ρ = (spMap q ≫ e.inv) ≫ (equalizer.ι f g).left := by
      rw [he, Category.assoc, Iso.inv_hom_id_assoc, spMap, hq, Spec.map_comp]
    rw [h1]
    simp only [Category.assoc, hcond]
end GlobalTheory.CompanionTheory.Ar.TsField
