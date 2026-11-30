-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.exists_finset_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:13:12.889602+00:00
-- url     : https://prove2.me/submissions/cf965821-fb12-4aa7-bb21-498ce461792c

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionIntegral
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution {V F : Type} [CommRing V] [Field F] [Algebra V F]
    (B : Over (Spec (CommRingCat.of V))) [IsProper B.hom] (p : Spec (CommRingCat.of F) ⟶ B.left)
    (hp : p ≫ B.hom = Spec.map (CommRingCat.ofHom (algebraMap V F))) :
    ∃ S : Finset F, ∀ (W : Type) [CommRing W] [IsDomain W] [ValuationRing W] [Algebra V W] [Algebra W F]
      [IsScalarTower V W F], Function.Injective (algebraMap W F) →
      (∀ x ∈ S, ∃ a b : W, b ≠ 0 ∧ x * algebraMap W F b = algebraMap W F a) →
      ∃ l : Spec (CommRingCat.of W) ⟶ B.left, Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ l = p ∧
        l ≫ B.hom = Spec.map (CommRingCat.ofHom (algebraMap V W)) := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hpt, -⟩ := B.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (p (IsLocalRing.closedPoint F))) isOpen_univ
  have hU : IsAffineOpen U := hU
  obtain ⟨f, hf⟩ : ∃ f : Γ(B.left, U) ⟶ CommRingCat.of F, Spec.map f ≫ hU.fromSpec = p := by
    refine ⟨Spec.preimage (IsOpenImmersion.lift hU.fromSpec p ?_), ?_⟩
    · rintro _ ⟨y, rfl⟩
      rw [hU.range_fromSpec, Subsingleton.elim y (IsLocalRing.closedPoint F)]
      exact hpt
    · rw [Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, hg⟩ : ∃ g : CommRingCat.of V ⟶ Γ(B.left, U), Spec.map g = hU.fromSpec ≫ B.hom :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  have hgf : g ≫ f = CommRingCat.ofHom (algebraMap V F) :=
    Spec.map_injective (by rw [Spec.map_comp, hg, ← Category.assoc, hf, hp])
  have hft : g.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map g) := by rw [hg]; infer_instance
    exact HasRingHomProperty.Spec_iff.1 this
  let _ : Algebra V Γ(B.left, U) := g.hom.toAlgebra
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType V Γ(B.left, U) from hft).out
  refine ⟨s.image f.hom, fun W _ _ _ _ _ _ hinj hS => ?_⟩
  let K := FractionRing W
  let κ : K →+* F := IsFractionRing.lift hinj
  have hκ : ∀ a, κ (algebraMap W K a) = algebraMap W F a := fun a => IsFractionRing.lift_algebraMap hinj a
  have hV : ∀ r : V, f.hom (g.hom r) = κ (algebraMap W K (algebraMap V W r)) := fun r => by
    rw [hκ, ← IsScalarTower.algebraMap_apply]
    exact congrArg (fun q => q.hom r) hgf
  have hr : ∀ a, f.hom a ∈ κ.range := fun a => by
    have ha : a ∈ Algebra.adjoin V (s : Set Γ(B.left, U)) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, b, hb, e⟩ := hS _ (Finset.mem_image_of_mem _ hx)
      refine ⟨algebraMap W K a / algebraMap W K b, ?_⟩
      rw [map_div₀, hκ, hκ, ← e, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ hinj).2 hb)]
    | algebraMap r => exact ⟨_, (hV r).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e : K ≃+* κ.range := RingEquiv.ofBijective κ.rangeRestrict
    ⟨fun a b h => κ.injective (congrArg Subtype.val h), κ.rangeRestrict_surjective⟩
  let f' : Γ(B.left, U) →+* K := e.symm.toRingHom.comp (f.hom.codRestrict _ hr)
  have hf' : ∀ a, κ (f' a) = f.hom a := fun a => congrArg Subtype.val (e.apply_symm_apply ⟨f.hom a, hr a⟩)
  have hE : ValuativeCriterion.Existence B.hom := by
    have h : UniversallyClosed B.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let Q : ValuativeCommSq B.hom :=
    { R := W, K := K, i₁ := Spec.map (CommRingCat.ofHom f') ≫ hU.fromSpec,
      i₂ := Spec.map (CommRingCat.ofHom (algebraMap V W)),
      commSq := ⟨by
        rw [Category.assoc, ← hg, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext r
        exact κ.injective ((hf' _).trans (hV r))⟩ }
  obtain ⟨⟨l, h1, h2⟩⟩ := hE Q
  refine ⟨l, ?_, h2⟩
  have e₁ : CommRingCat.ofHom (algebraMap W F) = CommRingCat.ofHom (algebraMap W K) ≫ CommRingCat.ofHom κ := by
    ext a; exact (hκ a).symm
  have e₂ : f = CommRingCat.ofHom f' ≫ CommRingCat.ofHom κ := by
    ext a; exact (hf' a).symm
  rw [e₁, Spec.map_comp, Category.assoc, ← hf, e₂, Spec.map_comp, Category.assoc]
  exact congrArg _ h1
end GlobalTheory.TorsionIntegral
