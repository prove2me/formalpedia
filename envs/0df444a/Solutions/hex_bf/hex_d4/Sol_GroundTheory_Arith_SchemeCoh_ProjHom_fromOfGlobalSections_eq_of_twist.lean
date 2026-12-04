-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjHom.fromOfGlobalSections_eq_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:46:59.419536+00:00
-- url     : https://prove2.me/submissions/2811e81f-ec15-4e66-b79e-eed5ef02b35e

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Theorems.hex_71.hex_8c.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjHom_corr_fromOfGlobalSections__ce9e3ee9af8b
import Theorems.hex_58.hex_3d.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjHom_mul_pow_cancel__dec9a9a46d58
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
    (hr : ∀ i, r i ∈ 𝒜 (d i)) (hcov : ⨆ i, Proj.basicOpen 𝒜 (r i) = ⊤)
    (f' : A →+* Γ(X, ⊤)) (hf' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f' = ⊤)
    (c : Γ(X, ⊤)) (hc : IsUnit c) (hff' : ∀ m a, a ∈ 𝒜 m → f' a = c ^ m * f a) :
    Proj.fromOfGlobalSections 𝒜 f' hf' = Proj.fromOfGlobalSections 𝒜 f hf := by
  have hb : ∀ i, X.basicOpen (f' (r i)) = X.basicOpen (f (r i)) := fun i => by
    rw [hff' _ _ (hr i), Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (hc.pow _), top_inf_eq]
  refine eq_fromOfGlobalSections _ _ r d hd hr hcov _
    (fun i => (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f' hf' (hd i) (hr i)).trans (hb i))
    fun i k a ha => ?_
  have hle : X.basicOpen (f (r i)) ≤
      Proj.fromOfGlobalSections 𝒜 f' hf' ⁻¹ᵁ Proj.basicOpen 𝒜 (r i) :=
    ((Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f' hf' (hd i) (hr i)).trans (hb i)).ge
  exact mul_pow_cancel' (X.basicOpen (f (r i))).ι.appTop.hom hc k (d i) (hff' _ _ (hr i))
    (hff' _ _ ha) (corr_fromOfGlobalSections' 𝒜 f' hf' (hd i) (hr i) _ (hb i) hle k a ha)
end GroundTheory.Arith.SchemeCoh.ProjHom
