-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjHom.corr_fromOfGlobalSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:01:11.784747+00:00
-- url     : https://prove2.me/submissions/a5bee108-37d0-4d6f-9252-5570400ed4ad

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Theorems.hex_96.hex_39.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_specCorr_comp
import Theorems.hex_4f.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_specCorr_toSpecAway_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
section
open CategoryTheory
universe v u
theorem _root_.solution._simp_1_2 :
  ∀ {obj : Type u} [self : CategoryTheory.Category.{v, u} obj] {W X Y Z : obj}
    (f :
      @Quiver.Hom.{v, u} obj
        (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self)) W
        X)
    (g :
      @Quiver.Hom.{v, u} obj
        (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self)) X
        Y)
    (h :
      @Quiver.Hom.{v, u} obj
        (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self)) Y
        Z),
    @Eq.{v + 1}
      (@Quiver.Hom.{v, u} obj
        (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self)) W
        Z)
      (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) W X Z f
        (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) X Y Z
          g h))
      (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) W Y Z
        (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) W X Y
          f g)
        h) :=
  fun {obj : Type u} [self : CategoryTheory.Category.{v, u} obj] {W X Y Z : obj}
      (f :
        @Quiver.Hom.{v, u} obj
          (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self))
          W X)
      (g :
        @Quiver.Hom.{v, u} obj
          (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self))
          X Y)
      (h :
        @Quiver.Hom.{v, u} obj
          (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self))
          Y Z) =>
    @Eq.symm.{v + 1}
      (@Quiver.Hom.{v, u} obj
        (@CategoryTheory.CategoryStruct.toQuiver.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self)) W
        Z)
      (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) W Y Z
        (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) W X Y
          f g)
        h)
      (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) W X Z f
        (@CategoryTheory.CategoryStruct.comp.{v, u} obj (@CategoryTheory.Category.toCategoryStruct.{v, u} obj self) X Y Z
          g h))
      (@CategoryTheory.Category.assoc.{v, u} obj self W X Y Z f g h)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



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
namespace GroundTheory.Arith.SchemeCoh.ProjHom
private theorem _root_.p2mImportedProof {r : A} {d : ℕ} (hd : 0 < d) (hr : r ∈ 𝒜 d) (k : ℕ) (a : A)
    (ha : a ∈ 𝒜 (k • d)) :
    corr 𝒜 (Proj.fromOfGlobalSections 𝒜 f hf) r (X.basicOpen (f r))
      (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hd hr).ge (Away.mk 𝒜 hr k a ha) *
      (X.basicOpen (f r)).ι.appTop (f r) ^ k = (X.basicOpen (f r)).ι.appTop (f a) := by
  rw [corr, Proj.fromOfGlobalSections_resLE 𝒜 f hf hd hr, Proj.toBasicOpenOfGlobalSections]
  simp only [Category.assoc, ← Proj.basicOpenIsoSpec_hom 𝒜 r hr hd, Iso.inv_hom_id,
    Category.comp_id]
  simp only [_root_.solution._simp_1_2]
  rw [specCorr_comp]
  change ((CommRingCat.ofHom _ ≫ (Scheme.ΓSpecIso _).inv ≫ (toSpecAway (f r)).appTop) _) * _ = _
  rw [← specCorr_toSpecAway_apply, ← specCorr_toSpecAway_apply, ← map_pow]
  rw [ConcreteCategory.comp_apply (CommRingCat.ofHom _), ← map_mul]
  congr 1
  simp only [CommRingCat.hom_ofHom, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.map_mk']
  rw [← map_pow, ← map_pow f]
  exact IsLocalization.mk'_spec (Localization.Away (f r)) (f a) _
end GroundTheory.Arith.SchemeCoh.ProjHom

private abbrev p2mImportedClaim.{p2mUniv0,p2mUniv1} : Prop := type_of% @p2mImportedProof.{p2mUniv0,p2mUniv1}
theorem _root_.solution.{p2mUniv0,p2mUniv1} : p2mImportedClaim.{p2mUniv0,p2mUniv1} := @p2mImportedProof.{p2mUniv0,p2mUniv1}
