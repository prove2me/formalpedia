-- Prove2me | solution 1 for GlobalTheory.OneArcCompare.mono_spMap_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:27:44.423831+00:00
-- url     : https://prove2.me/submissions/1193aa2d-a60f-4aae-b43c-b9879b0b24b3

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_44.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FractionGeneratorsArcs
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.FractionGeneratorsArcs
namespace GlobalTheory.OneArcCompare
theorem _root_.solution {O F : Type} [CommRing O] [Field F] [CharZero F] [FiniteDimensional ℚ F] (β : O →+* F) :
    Mono (spMap β) ↔ GeneratesFrac β := by
  have e : Mono (spMap β) ↔ Epi (CommRingCat.ofHom β) := by
    constructor
    · intro h
      have h' : Mono (Scheme.Spec.map (CommRingCat.ofHom β).op) := h
      have := Scheme.Spec.mono_of_mono_map h'
      exact (inferInstance : Epi (CommRingCat.ofHom β).op.unop)
    · intro h
      exact (inferInstance : Mono (Scheme.Spec.map (CommRingCat.ofHom β).op))
  rw [e]
  constructor
  · intro h x
    let K : Subfield F := Subfield.closure (Set.range β)
    let β₁ : O →+* K := β.codRestrict K fun r => Subfield.subset_closure ⟨r, rfl⟩
    have h₁ : Epi (CommRingCat.ofHom β₁ ≫ CommRingCat.ofHom K.subtype) := h
    have h₂ : Epi (CommRingCat.ofHom K.subtype) := epi_of_epi (CommRingCat.ofHom β₁) _
    have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have h₃ : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
    obtain ⟨⟨x', hx'⟩, rfl⟩ := RingHom.surjective_of_epi_of_finite (CommRingCat.ofHom K.subtype) h₃ x
    obtain ⟨p, hp, q, hq, rfl⟩ := Subfield.mem_closure_iff.1 hx'
    have hc : Subring.closure (Set.range β) = β.range := Subring.closure_eq β.range
    rw [hc] at hp hq
    obtain ⟨r, rfl⟩ := hp
    obtain ⟨s, rfl⟩ := hq
    by_cases hs : β s = 0
    · exact ⟨0, 1, by simp, by simp [hs]⟩
    · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩
  · intro h
    refine ⟨fun {A} f g hfg => ?_⟩
    ext x
    obtain ⟨r, s, hs, hx⟩ := h x
    have k : ∀ r, f.hom (β r) = g.hom (β r) := fun r => congrArg (fun q => q.hom r) hfg
    have hu : IsUnit (f.hom (β s)) := (IsUnit.mk0 _ hs).map f.hom
    refine hu.mul_right_cancel ?_
    rw [← map_mul, hx, k r, k s, ← map_mul, hx]
end GlobalTheory.OneArcCompare
