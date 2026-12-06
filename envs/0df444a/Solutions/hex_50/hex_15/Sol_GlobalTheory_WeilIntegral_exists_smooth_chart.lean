-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.exists_smooth_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:52:52.431554+00:00
-- url     : https://prove2.me/submissions/a2c2882c-8a7d-4829-ac8e-6899705a5763

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_aa.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValuesIntegral
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_HTLat_Tate_map_injective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral
namespace GlobalTheory.WeilIntegral
theorem _root_.solution {O : Type} [CommRing O] (X : Over (Sp O)) [Smooth X.hom] (W : X.left.Opens)
    (B : Type) [CommRing B] [Algebra O B] [IsLocalRing B] (w : specO O B ⟶ X) (hw : InOpen W w) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (_ : Algebra.Smooth O R) (θ : R →ₐ[O] B)
      (r : specO O R ⟶ X), ptMap θ ≫ r = w ∧ InOpen W r := by
  let w₀ : Spec (CommRingCat.of B) ⟶ X.left := w.left
  have hx : w₀ (IsLocalRing.closedPoint B) ∈ W := by
    have : IsLocalRing.closedPoint B ∈ w₀ ⁻¹ᵁ W := by
      rw [show w₀ ⁻¹ᵁ W = ⊤ from hw]; trivial
    exact this
  obtain ⟨R, f, hf, h1, h2⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  have hr : Set.range w₀ ⊆ Set.range f := by
    have : w₀ ⁻¹ᵁ f.opensRange = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem w₀ h1
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ w₀ ⁻¹ᵁ f.opensRange := by rw [this]; trivial
    exact hy
  let l := IsOpenImmersion.lift f w₀ hr
  have hl : l ≫ f = w₀ := IsOpenImmersion.lift_fac _ _ _
  let α : CommRingCat.of O ⟶ R := Spec.preimage (f ≫ X.hom)
  have hα : Spec.map α = f ≫ X.hom := Spec.map_preimage _
  letI : Algebra O R := α.hom.toAlgebra
  have hs : Smooth (Spec.map α) := by rw [hα]; infer_instance
  have hs' : α.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hs
  let β : R ⟶ CommRingCat.of B := Spec.preimage l
  have hβ : Spec.map β = l := Spec.map_preimage _
  have hc : α ≫ β = CommRingCat.ofHom (algebraMap O B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hα, hβ, ← Category.assoc, hl]
    exact Over.w w
  let θ : R →ₐ[O] B := ⟨β.hom, fun a => congrArg (fun g => g.hom a) hc⟩
  refine ⟨R, inferInstance, inferInstance, hs', θ, Over.homMk f hα.symm, ?_, ?_⟩
  · ext1
    exact (congrArg (· ≫ f) hβ).trans hl
  · exact top_le_iff.1 fun y _ => h2 ⟨y, rfl⟩
end GlobalTheory.WeilIntegral
