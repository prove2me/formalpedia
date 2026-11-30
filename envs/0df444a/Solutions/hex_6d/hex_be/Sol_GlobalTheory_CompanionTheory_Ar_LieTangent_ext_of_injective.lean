-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.ext_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:18:28.137351+00:00
-- url     : https://prove2.me/submissions/1fdacaff-e8a4-4ac6-aa4e-89baa2622d0b

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.LieTangent
variable {R R' : Type} [CommRing R] [CommRing R']
variable {S : Scheme.{0}} {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
variable {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieTangent
theorem _root_.solution [IsLocalRing R] {φ : R →+* R'} (hφ : Function.Injective φ) {Y : Scheme.{0}}
    {v v' : Spec (CommRingCat.of R) ⟶ Y} (hc : v (IsLocalRing.closedPoint R) = v' (IsLocalRing.closedPoint R))
    (h : Spec.map (CommRingCat.ofHom φ) ≫ v = Spec.map (CommRingCat.ofHom φ) ≫ v') : v = v' := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hq, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (v (IsLocalRing.closedPoint R))) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have key : ∀ u : Spec (CommRingCat.of R) ⟶ Y, u (IsLocalRing.closedPoint R) ∈ U →
      ∃ a : Γ(Y, U) ⟶ CommRingCat.of R, Spec.map a ≫ hU.fromSpec = u := by
    intro u hu
    have hr : Set.range u ⊆ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      rintro _ ⟨t, rfl⟩
      have := Scheme.preimage_eq_top_of_closedPoint_mem (R := CommRingCat.of R) u hu
      exact (this.ge (Set.mem_univ t) : t ∈ u ⁻¹ᵁ U)
    exact ⟨Spec.preimage (IsOpenImmersion.lift hU.fromSpec u hr), by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  obtain ⟨a, rfl⟩ := key v hq
  obtain ⟨a', rfl⟩ := key v' (hc ▸ hq)
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at h
  have h2 := Spec.map_injective h
  have : a = a' := by
    ext t
    exact hφ (congrArg (fun g => g.hom t) h2)
  rw [this]
end GlobalTheory.CompanionTheory.Ar.LieTangent
