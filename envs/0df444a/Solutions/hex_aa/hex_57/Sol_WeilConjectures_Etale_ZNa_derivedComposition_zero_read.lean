-- Prove2me | solution 1 for WeilConjectures.Etale.ZNa.derivedComposition_zero_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:53.145777+00:00
-- url     : https://prove2.me/submissions/9519c2c8-518f-42ec-b439-c19699ad9168

import Mathlib
import Theorems.hex_4b.hex_bf.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactSingle_resolution_fac
import Theorems.hex_fe.hex_3e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedPlusReadNatIso_fac_resolution
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_c0.hex_ec.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlus_map_quotient
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
import Theorems.hex_8e.hex_23.Thm_WeilConjectures_Homological_pushHomologyExtendNatIsoReadback_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ZNa.derivedComposition_zero_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso rightDerivedExactNatIso exactPlusSingleNatIso rightDerivedPlusReadNatIso rightDerivedPlusReadNatIso_fac_resolution derivedPushReadbackIso derivedPushResolutionIso resolutionPlus toResolutionPlus rightDerivedExactSingle_resolution_fac cochainPlusHomologyNatIsoReadback pushHomologyExtendNatIsoReadback)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso mapExtendIso functorHomotopyPlusIso functorHomotopyPlusIso_hom)
open WeilConjectures.CurveTrace.DerivedResolution (acyclicComplexIso)
open WeilConjectures.TraceFormula.Proj (extendMapG mapXG_some)
open WeilConjectures.Etale.DerivedPushCocycle (mapHomotopyCategoryPlusCompIso_inv_app_quotient mapHomotopyCategoryPlus_map_quotient mapHomotopyCategoryPlusIso_hom_app_quotient rightDerivedOfNatIso_fac_app rightDerivedCompositionNatIso_fac_app)
open WeilConjectures.Homological (pushHomologyExtendNatIsoReadback_hom_app)

namespace WeilConjectures.Etale.ZNa

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B]
  (F₁ : A ⥤ B) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [F₁.PreservesInjectiveObjects]
  (F₂ : B ⥤ C) [F₂.Additive] [PreservesFiniteLimits F₂]
  {F₃ : A ⥤ C} [F₃.Additive] [PreservesFiniteLimits F₃]

private instance zna_unitIso {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] (G : A ⥤ D) [G.Additive]
    {Y : A} (R : InjectiveResolution Y) :
    IsIso (G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R))) := by
  let _ (n : ℤ) : Injective ((resolutionPlus R).obj.X n) :=
    inferInstanceAs (Injective (R.cochainComplex.X n))
  infer_instance

def znaPhi (α : F₁ ⋙ F₂ ≅ F₃) {X : A} (R : InjectiveResolution X) :
    F₃.mapCochainComplexPlus.obj (resolutionPlus R) ⟶
      F₂.mapCochainComplexPlus.obj (resolutionPlus (exactMappedInjectiveResolution F₁ R)) :=
  ObjectProperty.homMk
    ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℤ)).app R.cochainComplex ≫
      (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map (mapExtendIso F₁ R.cocomplex).hom)

def znaPsi (α : F₁ ⋙ F₂ ≅ F₃) {X : A} (R : InjectiveResolution X) :
    (F₃.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex ⟶
      (F₂.mapHomologicalComplex (ComplexShape.up ℕ)).obj (exactMappedInjectiveResolution F₁ R).cocomplex :=
  (NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℕ)).app R.cocomplex

private theorem zna_acyc_hom {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] (G : A ⥤ D) [G.Additive]
    {Y : A} (R : InjectiveResolution Y) :
    G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R)) ≫
      (acyclicComplexIso G (resolutionPlus R)).hom =
    DerivedCategory.Plus.Qh.map ((functorHomotopyPlusIso G (resolutionPlus R)).hom) := by
  simp [acyclicComplexIso]

omit [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃] in
set_option maxHeartbeats 1600000 in

theorem zna_dres (α : F₁ ⋙ F₂ ≅ F₃) {X : A} (R : InjectiveResolution X) :
    (rightDerivedOfNatIso α.symm).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
      (rightDerivedCompositionNatIso F₁ F₂).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
      F₂.rightDerivedFunctorPlus.map
        ((rightDerivedExactNatIso F₁).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
          (exactPlusSingleNatIso F₁ 0).hom.app X) ≫
      (derivedPushResolutionIso F₂ (exactMappedInjectiveResolution F₁ R)).hom =
    (derivedPushResolutionIso F₃ R).hom ≫ DerivedCategory.Plus.Q.map (znaPhi F₁ F₂ α R) := by
  let J := exactMappedInjectiveResolution F₁ R
  let dinv : F₁.mapCochainComplexPlus.obj (resolutionPlus R) ⟶ resolutionPlus J :=
    ObjectProperty.homMk (mapExtendIso F₁ R.cocomplex).hom

  have hD1 : ((rightDerivedExactNatIso F₁).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
      (exactPlusSingleNatIso F₁ 0).hom.app X) ≫ toResolutionPlus J =
      (derivedPushResolutionIso F₁ R).hom ≫ DerivedCategory.Plus.Q.map dinv := by
    have h := rightDerivedExactSingle_resolution_fac F₁ R
    dsimp only at h
    rw [← h]
    simp only [Category.assoc, ← Functor.map_comp]
    have e : (ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F₁ R)).hom ≫ dinv = 𝟙 _ := by
      ext : 1
      simp [dinv, exactMappedInjectiveResolutionCochainIso]
    rw [e, CategoryTheory.Functor.map_id, Category.comp_id]

  have hnat : (rightDerivedOfNatIso α.symm).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
      (rightDerivedCompositionNatIso F₁ F₂).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
      F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map (toResolutionPlus R)) =
      F₃.rightDerivedFunctorPlus.map (toResolutionPlus R) ≫
        (rightDerivedOfNatIso α.symm).hom.app (DerivedCategory.Plus.Q.obj (resolutionPlus R)) ≫
        (rightDerivedCompositionNatIso F₁ F₂).hom.app (DerivedCategory.Plus.Q.obj (resolutionPlus R)) := by
    have n1 := (rightDerivedCompositionNatIso F₁ F₂).hom.naturality (toResolutionPlus R)
    have n2 := (rightDerivedOfNatIso α.symm).hom.naturality (toResolutionPlus R)
    simp only [Functor.comp_map] at n1
    rw [← n1, ← reassoc_of% n2]

  have hG : (rightDerivedOfNatIso α.symm).hom.app (DerivedCategory.Plus.Q.obj (resolutionPlus R)) ≫
      (rightDerivedCompositionNatIso F₁ F₂).hom.app (DerivedCategory.Plus.Q.obj (resolutionPlus R)) ≫
      F₂.rightDerivedFunctorPlus.map ((acyclicComplexIso F₁ (resolutionPlus R)).hom ≫ DerivedCategory.Plus.Q.map dinv) ≫
      (acyclicComplexIso F₂ (resolutionPlus J)).hom =
      (acyclicComplexIso F₃ (resolutionPlus R)).hom ≫ DerivedCategory.Plus.Q.map (znaPhi F₁ F₂ α R) := by
    let K := (HomotopyCategory.Plus.quotient A).obj (resolutionPlus R)
    rw [← cancel_epi (F₃.rightDerivedFunctorPlusUnit.app K), reassoc_of% (zna_acyc_hom F₃ R)]
    erw [reassoc_of% (rightDerivedOfNatIso_fac_app α.symm K),
      reassoc_of% (rightDerivedCompositionNatIso_fac_app F₁ F₂ K)]
    rw [← F₂.rightDerivedFunctorPlus.map_comp_assoc (F₁.rightDerivedFunctorPlusUnit.app K),
      reassoc_of% (zna_acyc_hom F₁ R)]
    have n3 := F₂.rightDerivedFunctorPlusUnit.naturality
      ((functorHomotopyPlusIso F₁ (resolutionPlus R)).hom ≫ (HomotopyCategory.Plus.quotient B).map dinv)
    simp only [Functor.comp_map] at n3
    have hm : DerivedCategory.Plus.Qh.map (functorHomotopyPlusIso F₁ (resolutionPlus R)).hom ≫
        DerivedCategory.Plus.Q.map dinv = DerivedCategory.Plus.Qh.map
          ((functorHomotopyPlusIso F₁ (resolutionPlus R)).hom ≫ (HomotopyCategory.Plus.quotient B).map dinv) := by
      rw [Functor.map_comp]; rfl
    erw [hm, ← reassoc_of% n3]
    erw [zna_acyc_hom F₂ J]
    have hq : DerivedCategory.Plus.Q.map (znaPhi F₁ F₂ α R) =
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map (znaPhi F₁ F₂ α R)) := rfl
    erw [hq]
    simp only [← Functor.map_comp]
    congr 1
    rw [mapHomotopyCategoryPlusIso_hom_app_quotient, mapHomotopyCategoryPlusCompIso_inv_app_quotient,
      functorHomotopyPlusIso_hom, functorHomotopyPlusIso_hom, functorHomotopyPlusIso_hom, Category.id_comp,
      mapHomotopyCategoryPlus_map_quotient]
    erw [Category.comp_id, Category.id_comp]
    simp only [← Functor.map_comp]
    congr 1
    ext n : 2
    simp [znaPhi, dinv]
    rfl

  have hP1 : (derivedPushResolutionIso F₁ R).hom = F₁.rightDerivedFunctorPlus.map (toResolutionPlus R) ≫
      (acyclicComplexIso F₁ (resolutionPlus R)).hom := rfl
  have hP2 : (derivedPushResolutionIso F₂ J).hom = F₂.rightDerivedFunctorPlus.map (toResolutionPlus J) ≫
      (acyclicComplexIso F₂ (resolutionPlus J)).hom := rfl
  have hP3 : (derivedPushResolutionIso F₃ R).hom = F₃.rightDerivedFunctorPlus.map (toResolutionPlus R) ≫
      (acyclicComplexIso F₃ (resolutionPlus R)).hom := rfl
  rw [hP2, ← Functor.map_comp_assoc, hD1, hP1, Category.assoc, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hnat, hG, hP3, Category.assoc]

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]
  [EnoughInjectives B] [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃] in

theorem zna_extend (α : F₁ ⋙ F₂ ≅ F₃) {X : A} (R : InjectiveResolution X) :
    (znaPhi F₁ F₂ α R).hom ≫ extendMapG F₂ ComplexShape.embeddingUpNat
        (𝟙 ((F₂.mapHomologicalComplex _).obj (exactMappedInjectiveResolution F₁ R).cocomplex)) =
      extendMapG F₃ ComplexShape.embeddingUpNat (𝟙 ((F₃.mapHomologicalComplex _).obj R.cocomplex)) ≫
        HomologicalComplex.extendMap (znaPsi F₁ F₂ α R) ComplexShape.embeddingUpNat := by
  ext i
  obtain ⟨n, rfl⟩ | ⟨n, rfl⟩ : (∃ n : ℕ, i = (n : ℤ)) ∨ (∃ n : ℕ, i = Int.negSucc n) := by
    rcases i with n | n
    exacts [Or.inl ⟨n, rfl⟩, Or.inr ⟨n, rfl⟩]
  · have hf : ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl
    have hr := ComplexShape.embeddingUpNat.r_eq_some hf
    simp only [HomologicalComplex.comp_f]
    rw [HomologicalComplex.extendMap_f _ _ hf]
    dsimp only [extendMapG]
    rw [mapXG_some F₂ _ hr, mapXG_some F₃ _ hr]
    simp [znaPhi, znaPsi, mapExtendIso, WeilConjectures.CurveTrace.mapExtendComponent,
      HomologicalComplex.extendXIso]
    have nat := α.inv.naturality (HomologicalComplex.extend.XIso R.cocomplex hr).hom
    dsimp only [Functor.comp_map] at nat
    erw [← F₂.map_comp_assoc (HomologicalComplex.extend.XIso ((F₁.mapHomologicalComplex _).obj R.cocomplex) hr).inv,
      Iso.inv_hom_id]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    erw [← reassoc_of% nat, Category.id_comp, Category.id_comp]
  · apply IsZero.eq_of_tgt
    exact HomologicalComplex.isZero_extend_X _ _ _ (by intro i; simp)

omit [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃] in
set_option maxHeartbeats 1600000 in

theorem zna_read (α : F₁ ⋙ F₂ ≅ F₃) {X : A} (R : InjectiveResolution X) :
    (DerivedCategory.Plus.homologyFunctor C ((0 : ℕ) : ℤ)).map
        ((rightDerivedOfNatIso α.symm).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
          (rightDerivedCompositionNatIso F₁ F₂).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
          F₂.rightDerivedFunctorPlus.map
            ((rightDerivedExactNatIso F₁).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
              (exactPlusSingleNatIso F₁ 0).hom.app X)) ≫
      (derivedPushReadbackIso F₂ (exactMappedInjectiveResolution F₁ R) 0).hom =
    (derivedPushReadbackIso F₃ R 0).hom ≫ HomologicalComplex.homologyMap (znaPsi F₁ F₂ α R) 0 := by
  have hR2 : (derivedPushReadbackIso F₂ (exactMappedInjectiveResolution F₁ R) 0).hom =
      (DerivedCategory.Plus.homologyFunctor C ((0 : ℕ) : ℤ)).map
          (derivedPushResolutionIso F₂ (exactMappedInjectiveResolution F₁ R)).hom ≫
        (cochainPlusHomologyNatIsoReadback C ((0 : ℕ) : ℤ)).hom.app _ ≫
        (pushHomologyExtendNatIsoReadback F₂ 0).hom.app (exactMappedInjectiveResolution F₁ R).cocomplex := rfl
  have hR3 : (derivedPushReadbackIso F₃ R 0).hom =
      (DerivedCategory.Plus.homologyFunctor C ((0 : ℕ) : ℤ)).map (derivedPushResolutionIso F₃ R).hom ≫
        (cochainPlusHomologyNatIsoReadback C ((0 : ℕ) : ℤ)).hom.app _ ≫
        (pushHomologyExtendNatIsoReadback F₃ 0).hom.app R.cocomplex := rfl
  have hd := congrArg (DerivedCategory.Plus.homologyFunctor C ((0 : ℕ) : ℤ)).map (zna_dres F₁ F₂ α R)
  simp only [Functor.map_comp] at hd
  have hc := (cochainPlusHomologyNatIsoReadback C ((0 : ℕ) : ℤ)).hom.naturality (znaPhi F₁ F₂ α R)
  simp only [Functor.comp_map] at hc
  have he := congrArg (fun f => HomologicalComplex.homologyMap f ((0 : ℕ) : ℤ)) (zna_extend F₁ F₂ α R)
  simp only [HomologicalComplex.homologyMap_comp] at he
  have hx := HomologicalComplex.extendHomologyIso_hom_naturality (znaPsi F₁ F₂ α R) ComplexShape.embeddingUpNat
    (j := 0) (j' := ((0 : ℕ) : ℤ)) rfl
  rw [hR2, hR3, pushHomologyExtendNatIsoReadback_hom_app, pushHomologyExtendNatIsoReadback_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hd]
  erw [reassoc_of% hc]
  erw [reassoc_of% he]
  rw [hx]

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]
  [EnoughInjectives B] [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃] in

theorem zna_aug (α : F₁ ⋙ F₂ ≅ F₃) {X : A} (R : InjectiveResolution X) :
    α.inv.app X ≫ (exactMappedInjectiveResolution F₁ R).toRightDerivedZero' F₂ ≫
        (CochainComplex.isoHomologyπ₀ _).hom =
      R.toRightDerivedZero' F₃ ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
        HomologicalComplex.homologyMap (znaPsi F₁ F₂ α R) 0 := by
  have h1 : α.inv.app X ≫ (exactMappedInjectiveResolution F₁ R).toRightDerivedZero' F₂ =
      R.toRightDerivedZero' F₃ ≫ HomologicalComplex.cyclesMap (znaPsi F₁ F₂ α R) 0 := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ _)]
    simp only [Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles,
      HomologicalComplex.cyclesMap_i, InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    simp [znaPsi, exactMappedInjectiveResolution]
  rw [reassoc_of% h1]
  simp [CochainComplex.isoHomologyπ₀]

/-- Degree-zero reading of the derived composition isomorphism -/
theorem _root_.solution (α : F₁ ⋙ F₂ ≅ F₃) (X : A) :
    (DerivedCategory.Plus.homologyFunctor C ((0 : ℕ) : ℤ)).map
        ((rightDerivedOfNatIso α.symm).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
          (rightDerivedCompositionNatIso F₁ F₂).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
          F₂.rightDerivedFunctorPlus.map
            ((rightDerivedExactNatIso F₁).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
              (exactPlusSingleNatIso F₁ 0).hom.app X)) ≫
      (rightDerivedPlusReadNatIso F₂ 0).hom.app (F₁.obj X) ≫ F₂.rightDerivedZeroIsoSelf.hom.app (F₁.obj X) =
    (rightDerivedPlusReadNatIso F₃ 0).hom.app X ≫ F₃.rightDerivedZeroIsoSelf.hom.app X ≫ α.inv.app X := by
  let R := injectiveResolution X
  let J := exactMappedInjectiveResolution F₁ R
  rw [rightDerivedPlusReadNatIso_fac_resolution F₂ J 0, rightDerivedPlusReadNatIso_fac_resolution F₃ R 0]
  simp only [Category.assoc]
  rw [reassoc_of% (zna_read F₁ F₂ α R)]
  congr 1

  have k3 := R.toRightDerivedZero_eq F₃
  have k2 := J.toRightDerivedZero_eq F₂
  have L : R.toRightDerivedZero' F₃ ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
      HomologicalComplex.homologyMap (znaPsi F₁ F₂ α R) 0 ≫ (J.isoRightDerivedObj F₂ 0).inv ≫
        F₂.rightDerivedZeroIsoSelf.hom.app (F₁.obj X) = α.inv.app X := by
    rw [← reassoc_of% (zna_aug F₁ F₂ α R)]
    have : J.toRightDerivedZero' F₂ ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫ (J.isoRightDerivedObj F₂ 0).inv ≫
        F₂.rightDerivedZeroIsoSelf.hom.app (F₁.obj X) = 𝟙 _ := by
      rw [← reassoc_of% k2]; simp
    rw [this, Category.comp_id]
  have L' : R.toRightDerivedZero' F₃ ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
      (R.isoRightDerivedObj F₃ 0).inv ≫ F₃.rightDerivedZeroIsoSelf.hom.app X ≫ α.inv.app X = α.inv.app X := by
    rw [← reassoc_of% k3]; simp
  rw [← cancel_epi (R.toRightDerivedZero' F₃ ≫ (CochainComplex.isoHomologyπ₀ _).hom)]
  simp only [Category.assoc]
  exact L.trans L'.symm

end WeilConjectures.Etale.ZNa
end

end
