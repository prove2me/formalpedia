-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.chart_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:16:47.501744+00:00
-- url     : https://prove2.me/submissions/ef2c0dfb-a69a-4626-b046-7601dffd7f5e

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_24.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_genMap_toStalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {B : Type} [CommRing B] (θ : B →+* Ω) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (ξ : Spec (CommRingCat.of Ω) ⟶ X) (hξ : ξ = Spec.map (CommRingCat.ofHom θ) ≫ j)
    (p : Spec (.of B)) (h : genPt ξ ⤳ j p) :
    ∃ φ : B →+* X.presheaf.stalk (j p),
      (∀ b, genMap ξ ⟨j p, h⟩ (φ b) = θ b) ∧ (∀ s, s ∉ p.asIdeal → IsUnit (φ s)) ∧
      ∀ t, ∃ a s, s ∉ p.asIdeal ∧ t * φ s = φ a := by
  subst hξ
  have h' : genPt (Spec.map (CommRingCat.ofHom θ)) ⤳ p :=
    (j.isOpenEmbedding.isInducing.specializes_iff).1 h
  let e : X.presheaf.stalk (j p) ≅ (Spec (.of B)).presheaf.stalk p := asIso (j.stalkMap p)
  have key : X.presheaf.stalkSpecializes h ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom θ) ≫ j) =
      j.stalkMap p ≫ (Spec (.of B)).presheaf.stalkSpecializes h' ≫
        Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom θ)) := by
    rw [Scheme.stalkClosedPointTo_comp]
    exact Scheme.Hom.stalkSpecializes_stalkMap_assoc j _ _ h' _
  have hg : ∀ t, genMap (Spec.map (CommRingCat.ofHom θ) ≫ j) ⟨j p, h⟩ (e.inv.hom t) =
      genMap (Spec.map (CommRingCat.ofHom θ)) ⟨p, h'⟩ t := by
    intro t
    have h5 : genMap (Spec.map (CommRingCat.ofHom θ) ≫ j) ⟨j p, h⟩ (e.inv.hom t) =
        ((Spec (.of B)).presheaf.stalkSpecializes h' ≫
        Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom θ))).hom
          ((j.stalkMap p).hom (e.inv.hom t)) := congrArg (fun k => k.hom (e.inv.hom t)) key
    have h6 : (j.stalkMap p).hom (e.inv.hom t) = t := by
      change (e.hom).hom (e.inv.hom t) = t
      simp
    rw [h6] at h5
    exact h5
  haveI : p.asIdeal.IsPrime := p.isPrime
  let p' : PrimeSpectrum.Top B := p
  haveI hloc : IsLocalization.AtPrime ((structurePresheafInCommRingCat B).stalk p') p'.asIdeal :=
    inferInstance
  refine ⟨(StructureSheaf.toStalk B p ≫ e.inv).hom, ?_, ?_, ?_⟩
  · intro b
    exact (hg _).trans (genMap_toStalk θ p h' b)
  · intro s hs
    have h1 := IsLocalization.map_units (M := p'.asIdeal.primeCompl)
      ((structurePresheafInCommRingCat B).stalk p') (⟨s, hs⟩ : p'.asIdeal.primeCompl)
    exact h1.map e.inv.hom
  · intro t
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (M := p'.asIdeal.primeCompl)
      (S := (structurePresheafInCommRingCat B).stalk p') ((j.stalkMap p).hom t)
    refine ⟨a, s.1, s.2, ?_⟩
    have h7 := congrArg e.inv.hom hs
    have h8 : e.inv.hom ((j.stalkMap p).hom t) = t := by
      change (e.inv).hom ((e.hom).hom t) = t
      simp
    have h9 : e.inv.hom ((j.stalkMap p).hom t) * e.inv.hom ((StructureSheaf.toStalk B p).hom s.1) =
        e.inv.hom ((StructureSheaf.toStalk B p).hom a) := (map_mul e.inv.hom _ _).symm.trans h7
    rw [h8] at h9
    exact h9
end GlobalTheory.CompanionTheory.Ar.ClSch
