-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjHom.comp_fromOfGlobalSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:46:47.863349+00:00
-- url     : https://prove2.me/submissions/22ed53d8-4a02-4892-be32-3b90a6cd0f16

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Theorems.hex_9d.hex_5f.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_corr_fromOfGlobalSections
import Theorems.hex_bf.hex_9d.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_corr_comp
import Theorems.hex_01.hex_42.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_transfer
import Theorems.hex_d6.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_eq_fromOfGlobalSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {X : Scheme.{u}}
variable (f : A →+* Γ(X, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
variable {𝒜}
namespace GroundTheory.Arith.SchemeCoh.ProjHom
theorem _root_.solution {ι : Type*} (r : ι → A) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hr : ∀ i, r i ∈ 𝒜 (d i)) (hcov : ⨆ i, Proj.basicOpen 𝒜 (r i) = ⊤) {Y : Scheme.{u}}
    (h : Y ⟶ X) :
    h ≫ Proj.fromOfGlobalSections 𝒜 f hf = Proj.fromOfGlobalSections 𝒜 (h.appTop.hom.comp f)
      (by rw [← Ideal.map_map, hf, Ideal.map_top]) := by
  have hpreX : ∀ i, h ⁻¹ᵁ X.basicOpen (f (r i)) = Y.basicOpen ((h.appTop.hom.comp f) (r i)) :=
    fun i => Scheme.preimage_basicOpen h (f (r i))
  have hpre : ∀ i, (h ≫ Proj.fromOfGlobalSections 𝒜 f hf) ⁻¹ᵁ Proj.basicOpen 𝒜 (r i) =
      Y.basicOpen ((h.appTop.hom.comp f) (r i)) := fun i => by
    rw [Scheme.Hom.comp_preimage, Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf (hd i) (hr i),
      hpreX]
  refine eq_fromOfGlobalSections _ _ r d hd hr hcov _ hpre fun i k a ha => ?_
  have hW := (hpreX i).ge
  have hι : ∀ z, (h.resLE _ _ hW).appTop ((X.basicOpen (f (r i))).ι.appTop (f z)) =
      (Y.basicOpen ((h.appTop.hom.comp f) (r i))).ι.appTop ((h.appTop.hom.comp f) z) := fun z => by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    rfl
  rw [corr_comp 𝒜 h _ (r i) (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf (hd i) (hr i)).ge hW,
    ConcreteCategory.comp_apply]
  exact transfer _ (hι _) (hι _) k (corr_fromOfGlobalSections 𝒜 f hf (hd i) (hr i) k a ha)
end GroundTheory.Arith.SchemeCoh.ProjHom
