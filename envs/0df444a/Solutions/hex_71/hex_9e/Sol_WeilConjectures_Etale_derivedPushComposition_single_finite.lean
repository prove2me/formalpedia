-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushComposition_single_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:41.129776+00:00
-- url     : https://prove2.me/submissions/bb982f35-aa5e-4196-86ee-c1eabe945edf

import Mathlib
import Definitions.hex_b2.hex_62.Def_WeilConjectures_Homological_PlusCompIso
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
import Theorems.hex_15.hex_e4.Thm_WeilConjectures_Etale_derivedCompIso_Q
import Theorems.hex_38.hex_9e.Thm_WeilConjectures_Homological_derivedSingle_compIso
import Theorems.hex_ea.hex_5e.Thm_WeilConjectures_Homological_derivedSingle_natIso
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushComposition_single_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal
end

end

section

set_option autoImplicit false
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors ι_map_pullQIso plusQIso_naturality)
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso derivedNatIso_Q)
open WeilConjectures.Etale (derivedCompIso_Q)
open WeilConjectures.Homological (plusCompIso)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso rightDerivedExactNatIso rightDerivedExactNatIso_unit exactPlusSingleNatIso)
open WeilConjectures.Etale.DerivedPushCocycle (mapHomotopyCategoryPlusCompIso_hom_app_quotient mapHomotopyCategoryPlusCompIso_inv_app_quotient rightDerivedOfNatIso_fac_app rightDerivedCompositionNatIso_fac_app)

namespace WeilConjectures.Etale.C13k

section Lecture

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
  [HasDerivedCategory C] [HasDerivedCategory C'] (P : C ⥤ C') [P.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]

private lemma ι_map_pullFactors_hom (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map ((pullFactors P).hom.app ((HomotopyCategory.Plus.quotient C).obj L)) =
      P.mapDerivedCategory.map (plusQIso L).hom ≫ P.mapDerivedCategoryFactors.hom.app L.obj ≫
        (plusQIso (P.mapCochainComplexPlus.obj L)).inv :=
  ι_map_pullQIso P L

private lemma ι_map_pullFactors_inv (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map ((pullFactors P).inv.app ((HomotopyCategory.Plus.quotient C).obj L)) =
      (plusQIso (P.mapCochainComplexPlus.obj L)).hom ≫ P.mapDerivedCategoryFactors.inv.app L.obj ≫
        P.mapDerivedCategory.map (plusQIso L).inv := by
  rw [← cancel_epi (DerivedCategory.Plus.ι.map
    ((pullFactors P).hom.app ((HomotopyCategory.Plus.quotient C).obj L))),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, ι_map_pullFactors_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

omit [HasDerivedCategory C'] in
private lemma ι_map_Qh_quotient_map {L L' : CochainComplex.Plus C} (φ : L ⟶ L') :
    DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ)) =
      (plusQIso L).hom ≫ DerivedCategory.Q.map φ.hom ≫ (plusQIso L').inv := by
  rw [← cancel_mono (plusQIso L').hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact plusQIso_naturality φ

end Lecture

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  {F₁ : A ⥤ B} {F₂ : B ⥤ C} {F₃ : A ⥤ C} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂]
  [PreservesFiniteColimits F₂] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]

private lemma ι_map_plusCompIso (α : F₃ ≅ F₁ ⋙ F₂) (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((plusCompIso α).hom.app X) =
      (derivedNatIso α).hom.app (DerivedCategory.Plus.ι.obj X) ≫
        (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Plus.ι.obj X) :=
  congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
    (X := pullPlus F₃) (Y := pullPlus F₁ ⋙ pullPlus F₂)
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedNatIso α ≪≫ (derivedCompIso F₁ F₂).symm)).hom) X

private theorem plusCompIso_hom_app_quotient (α : F₃ ≅ F₁ ⋙ F₂) (L : CochainComplex.Plus A) :
    (pullFactors F₃).inv.app ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (plusCompIso α).hom.app (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map
          (X := F₃.mapCochainComplexPlus.obj L)
          (Y := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
          (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app L.obj))) ≫
        (pullFactors F₂).inv.app ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
        (pullPlus F₂).map ((pullFactors F₁).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hc : (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Q.obj L.obj) =
      (F₁ ⋙ F₂).mapDerivedCategoryFactors.hom.app L.obj ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).inv.app L.obj) ≫
        F₂.mapDerivedCategoryFactors.inv.app ((F₁.mapHomologicalComplex (.up ℤ)).obj L.obj) ≫
        F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app L.obj) := by
    rw [← cancel_epi ((derivedCompIso F₁ F₂).hom.app (DerivedCategory.Q.obj L.obj)),
      Iso.hom_inv_id_app, derivedCompIso_Q]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← DerivedCategory.Q.map_comp_assoc, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rfl
  have hn1 := (derivedNatIso α).hom.naturality (plusQIso L).hom
  have hn2 := (derivedCompIso F₁ F₂).inv.naturality (plusQIso L).hom
  have hn1' : (derivedNatIso α).hom.app (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L)) =
      F₃.mapDerivedCategory.map (plusQIso L).hom ≫ (derivedNatIso α).hom.app (DerivedCategory.Q.obj L.obj) ≫
        (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).inv := by
    rw [reassoc_of% hn1, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hn2' : (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L)) =
      (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).hom ≫
        (derivedCompIso F₁ F₂).inv.app (DerivedCategory.Q.obj L.obj) ≫
        F₂.mapDerivedCategory.map (F₁.mapDerivedCategory.map (plusQIso L).inv) := by
    simp only [Functor.comp_map] at hn2
    rw [reassoc_of% hn2, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hm : (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app L.obj ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).inv.app L.obj =
      (ObjectProperty.homMk (P := CochainComplex.plus C)
        (X := F₃.mapCochainComplexPlus.obj L)
        (Y := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
        ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app L.obj)).hom := by
    ext n
    simp
    try erw [Category.comp_id]
  have hQ := derivedNatIso_Q α L.obj
  simp only [Functor.map_comp, ι_map_plusCompIso, ι_map_pullFactors_inv, ι_map_Qh_quotient_map]
  change _ = _ ≫ _ ≫ F₂.mapDerivedCategory.map (DerivedCategory.Plus.ι.map _)
  rw [ι_map_pullFactors_inv]
  erw [hn1', hn2', hQ, hc]
  have c1 : F₃.mapDerivedCategory.map (plusQIso L).inv ≫ F₃.mapDerivedCategory.map (plusQIso L).hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have c2 : (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).inv ≫
      (F₁ ⋙ F₂).mapDerivedCategory.map (plusQIso L).hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% c1, Iso.inv_hom_id_app_assoc, reassoc_of% c2, Iso.inv_hom_id_app_assoc,
    ← DerivedCategory.Q.map_comp_assoc, hm]
  rw [CategoryTheory.Functor.map_comp (F₂.mapDerivedCategory), ← CategoryTheory.Functor.map_comp_assoc
    (F₂.mapDerivedCategory) (plusQIso (F₁.mapCochainComplexPlus.obj L)).inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem plusCompIso_single (α : F₃ ≅ F₁ ⋙ F₂) (F : A) (n : ℤ) :
    (plusCompIso α).hom.app ((DerivedCategory.Plus.singleFunctor _ n).obj F) ≫
        (pullPlus F₂).map ((exactPlusSingleNatIso F₁ n).hom.app F) ≫
        (exactPlusSingleNatIso F₂ n).hom.app (F₁.obj F) =
      (exactPlusSingleNatIso F₃ n).hom.app F ≫
        (DerivedCategory.Plus.singleFunctor _ n).map (α.hom.app F) := by
  have hp := ι_map_plusCompIso α ((DerivedCategory.Plus.singleFunctor _ n).obj F)
  have h2 : DerivedCategory.Plus.ι.map ((pullPlus F₂).map ((exactPlusSingleNatIso F₁ n).hom.app F)) =
      F₂.mapDerivedCategory.map ((F₁.mapDerivedCategorySingleFunctor n).hom.app F) := by
    rw [← WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]; rfl
  refine (ObjectProperty.fullyFaithfulι _).map_injective ?_
  simp only [Functor.map_comp]
  rw [hp, h2, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota,
    ← WeilConjectures.Homological.derivedSingle_compIso]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]
  exact WeilConjectures.Homological.derivedSingle_natIso α n F

variable [EnoughInjectives A] [EnoughInjectives B]

theorem derivedComposition_of_exact [F₁.PreservesInjectiveObjects] (α : F₁ ⋙ F₂ ≅ F₃) :
    (rightDerivedOfNatIso α).inv ≫ (rightDerivedCompositionNatIso F₁ F₂).hom ≫
        Functor.whiskerRight (rightDerivedExactNatIso F₁).hom F₂.rightDerivedFunctorPlus ≫
        Functor.whiskerLeft (pullPlus F₁) (rightDerivedExactNatIso F₂).hom =
      (rightDerivedExactNatIso F₃).hom ≫ (plusCompIso α.symm).hom := by
  refine Localization.natTrans_ext DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) fun K ↦ ?_
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  set N := (HomotopyCategory.Plus.quotient A).obj L
  have := WeilConjectures.TraceFormula.Glue.isIso_rightDerivedFunctorPlusUnit_of_exact F₃ N
  rw [← cancel_epi (F₃.rightDerivedFunctorPlusUnit.app N)]
  have hf := rightDerivedOfNatIso_fac_app α N
  have hinv : F₃.rightDerivedFunctorPlusUnit.app N ≫ (rightDerivedOfNatIso α).inv.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map (((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor (F₁ ⋙ F₂))).symm ≪≫
          Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor (F₁ ⋙ F₂) ≪≫ α)).inv.app N) ≫
        (F₁ ⋙ F₂).rightDerivedFunctorPlusUnit.app N := by
    rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom, Category.assoc, hf,
      ← DerivedCategory.Plus.Qh.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hc := rightDerivedCompositionNatIso_fac_app F₁ F₂ N
  have h1 := rightDerivedExactNatIso_unit F₁ N
  have h2 := (rightDerivedExactNatIso F₂).hom.naturality ((pullFactors F₁).inv.app N)
  have h3 := rightDerivedExactNatIso_unit F₂ (F₁.mapHomotopyCategoryPlus.obj N)
  have h4 := rightDerivedExactNatIso_unit F₃ N
  have h5 := plusCompIso_hom_app_quotient α.symm L
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [reassoc_of% hinv, reassoc_of% hc, reassoc_of% h4, h5, ← F₂.rightDerivedFunctorPlus.map_comp_assoc, h1]
  erw [h2]
  erw [reassoc_of% h3]
  rw [← DerivedCategory.Plus.Qh.map_comp_assoc]
  congr 2
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  rw [mapHomotopyCategoryPlusCompIso_inv_app_quotient, mapHomotopyCategoryPlusCompIso_hom_app_quotient,
    mapHomotopyCategoryPlusCompIso_inv_app_quotient, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext n
  simp
  erw [Category.id_comp, Category.comp_id]

end WeilConjectures.Etale.C13k

open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem ck_chase {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ Y₁ Y₂ : 𝒞}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {e : X₄ ⟶ X₅} {h : X₅ ⟶ X₆}
    {r : X₀ ⟶ Y₁} {x : Y₁ ⟶ X₄} {ε : Y₁ ⟶ Y₂} {s : Y₂ ⟶ X₆}
    (hA : a ≫ b ≫ c ≫ d = r ≫ x) (hB : x ≫ e ≫ h = ε ≫ s) :
    a ≫ b ≫ c ≫ d ≫ e ≫ h = r ≫ ε ≫ s := by
  rw [reassoc_of% hA, hB]

set_option backward.isDefEq.respectTransparency.types false in

/-- The derived composition of two finite pushforwards on single complexes in degree zero -/
theorem _root_.solution {X Y S : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (g : Y ⟶ S) [IsFinite g]
    (F : SmallEtaleAbelianSheaf X) :
    let SX := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0
    let SY := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y) 0
    let SS := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf S) 0
    (derivedPushCompositionNatIso f g).hom.app (SX.obj F) ≫
        (derivedPush g).map ((rightDerivedExactNatIso (smallEtalePushforward f)).hom.app (SX.obj F) ≫
          (exactPlusSingleNatIso (smallEtalePushforward f) 0).hom.app F) ≫
        (rightDerivedExactNatIso (smallEtalePushforward g)).hom.app (SY.obj ((smallEtalePushforward f).obj F)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward g) 0).hom.app ((smallEtalePushforward f).obj F) =
      (rightDerivedExactNatIso (smallEtalePushforward (f ≫ g))).hom.app (SX.obj F) ≫
        (exactPlusSingleNatIso (smallEtalePushforward (f ≫ g)) 0).hom.app F ≫
        SS.map ((smallEtalePushforwardComp f g).inv.app F) := by
  intro SX SY SS
  have : (smallEtalePushforward f).PreservesInjectiveObjects :=
    ⟨fun {_} _ ↦ WeilConjectures.TraceFormula.Proj.injective_pushforward f _⟩
  have hA := NatTrans.congr_app (C13k.derivedComposition_of_exact (smallEtalePushforwardComp f g)) (SX.obj F)
  have hB := C13k.plusCompIso_single (smallEtalePushforwardComp f g).symm F 0
  have hN := (rightDerivedExactNatIso (smallEtalePushforward g)).hom.naturality
    ((exactPlusSingleNatIso (smallEtalePushforward f) 0).hom.app F)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hA
  have hD : (derivedPushCompositionNatIso f g).hom.app (SX.obj F) =
      (rightDerivedOfNatIso (smallEtalePushforwardComp f g)).inv.app (SX.obj F) ≫
        (rightDerivedCompositionNatIso (smallEtalePushforward f) (smallEtalePushforward g)).hom.app (SX.obj F) := rfl
  rw [hD, Functor.map_comp, Category.assoc, Category.assoc]
  erw [reassoc_of% hN]
  exact ck_chase hA hB

end WeilConjectures.Etale
end

end
