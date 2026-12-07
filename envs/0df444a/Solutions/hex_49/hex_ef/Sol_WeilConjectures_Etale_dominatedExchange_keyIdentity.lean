-- Prove2me | solution 1 for WeilConjectures.Etale.dominatedExchange_keyIdentity
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:27.202685+00:00
-- url     : https://prove2.me/submissions/de0e497b-d3bb-47ac-9495-da954382433a

import Mathlib
import Definitions.hex_ca.hex_39.Def_WeilConjectures_Etale_DominatedExchangeKeyIdentityDefs
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_PoincareDuality_TraceFKSingleZeroCoefficientTransport
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Theorems.hex_4b.hex_bf.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactSingle_resolution_fac
import Theorems.hex_a5.hex_89.Thm_WeilConjectures_Etale_shriekPushId_single
import Theorems.hex_c3.hex_2c.Thm_WeilConjectures_Homological_exactPlusSingle_homology

attribute [local instance] WeilConjectures.Etale.ratEKShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dominatedExchange_keyIdentity`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.concentratedIso_homology WeilConjectures.PoincareDuality.TraceFK.homology_injective_concentrated WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK
open private concentratedIso_homology homology_injective_concentrated singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

set_option backward.isDefEq.respectTransparency.types false in

theorem concentratedDiagramIso_homology_fac_zero
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0] (x : D) :
    let H := DerivedCategory.Plus.homologyFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
      (DerivedCategory.homologyFunctor A 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
    H.map ((concentratedDiagramIso E 0).hom.app x) ≫ c.hom.app (H.obj (E.obj x)) = 𝟙 _ := by
  exact concentratedIso_homology (E.obj x) 0

theorem homology_ext_concentrated_zero
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K L : DerivedCategory.Plus A}
    [K.IsLE 0] [K.IsGE 0] [L.IsLE 0] [L.IsGE 0]
    {f g : K ⟶ L}
    (h : (DerivedCategory.Plus.homologyFunctor A 0).map f =
      (DerivedCategory.Plus.homologyFunctor A 0).map g) : f = g := by
  exact homology_injective_concentrated 0 h

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (plusQIso extendMapG extendMapG_f)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_single_quotient_fac
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] (X : B) :
    let HD := DerivedCategory.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0) HD ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    c.inv.app X ≫ HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app
        ((CochainComplex.singleFunctor B 0).obj X) =
      (singleObjHomologySelfIso (.up ℤ) 0 X).inv := by
  intro HD c
  have hs :
      (((SingleFunctors.evaluation B (DerivedCategory B) 0).mapIso
        (DerivedCategory.singleFunctorsPostcompQIso B)).hom.app X) = 𝟙 _ := by
    exact NatTrans.congr_app (DerivedCategory.singleFunctorsPostcompQIso_hom_hom B 0) X
  have hc : c.hom.app X =
      HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app
          ((CochainComplex.singleFunctor B 0).obj X) ≫
        (singleObjHomologySelfIso (.up ℤ) 0 X).hom := by
    simp only [c, DerivedCategory.Plus.singleFunctorιIso,
      DerivedCategory.singleFunctorCompHomologyFunctorIso, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, hs, Iso.refl_hom, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      DerivedCategory.singleFunctorIsoCompQ, HomologicalComplex.homologyFunctorSingleIso,
      NatIso.ofComponents_hom_app]
    repeat' first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp] |
      erw [Category.comp_id]
    all_goals rfl
  apply (cancel_mono (singleObjHomologySelfIso (.up ℤ) 0 X).hom).mp
  calc
    _ = c.inv.app X ≫ c.hom.app X := by
      erw [hc]
      try simp only [Category.assoc]
      all_goals rfl
    _ = 𝟙 _ := c.inv_hom_id_app X
    _ = _ := (singleObjHomologySelfIso (.up ℤ) 0 X).inv_hom_id.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (plusQIso extendMapG extendMapG_f)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_resolution_augmentation
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {X : B} (R : InjectiveResolution X) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    c.inv.app X ≫ H.map (toResolutionPlus R) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) ≫
      (extendReadNatIsoReadback B 0).hom.app R.cocomplex =
    (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 := by
  intro H c
  let HD := DerivedCategory.homologyFunctor B 0
  let LN : CochainComplex B ℕ := R.cocomplex
  let LZ : CochainComplex B ℤ := R.cochainComplex
  let SZ : CochainComplex B ℤ := (CochainComplex.singleFunctor B 0).obj X
  let SN : CochainComplex B ℕ := (single B (.up ℕ) 0).obj X
  let LR : CochainComplex.Plus B := resolutionPlus R
  let qR : DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj LR) ≅
      DerivedCategory.Q.obj LZ := plusQIso LR
  have hι : DerivedCategory.Plus.ι.map (toResolutionPlus R) =
      (DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X ≫
        DerivedCategory.Q.map R.ι' ≫ qR.inv := by
    unfold toResolutionPlus
    exact DerivedCategory.Plus.ι.map_preimage _
  have hb : (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) =
      HD.map qR.hom ≫ (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ := by
    change (𝟙 _ ≫ HD.map qR.hom ≫ 𝟙 _ ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ) = _
    simp only [Category.id_comp, Category.comp_id]
  have hn := (DerivedCategory.homologyFunctorFactors B 0).hom.naturality R.ι'
  change HD.map (DerivedCategory.Q.map R.ι') ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ =
    (DerivedCategory.homologyFunctorFactors B 0).hom.app SZ ≫ homologyMap R.ι' 0 at hn
  have hq : H.map (toResolutionPlus R) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) =
      HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app SZ ≫ homologyMap R.ι' 0 := by
    change HD.map (DerivedCategory.Plus.ι.map (toResolutionPlus R)) ≫ _ = _
    rw [hb, hι]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    exact congrArg (HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫ ·) hn
  have hz : (singleObjHomologySelfIso (.up ℤ) 0 X).inv ≫ homologyMap R.ι' 0 ≫
        (LN.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ)) rfl).hom =
      (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 := by
    let m : LN.homology 0 ⟶ LN.X 0 :=
      (CochainComplex.isoHomologyπ₀ LN).inv ≫ LN.iCycles 0
    apply (cancel_mono m).mp
    have hN : (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 ≫ m =
        (singleObjXSelf (.up ℕ) 0 X).inv ≫ R.ι.f 0 := by
      dsimp only [m]
      rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc]
      rw [← singleObjCyclesSelfIso_inv_homologyπ]
      simp only [Category.assoc, isoHomologyπ_hom_inv_id_assoc]
      erw [cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp only [Category.assoc]
    rw [hN]
    dsimp only [m]
    rw [← singleObjCyclesSelfIso_inv_homologyπ]
    simp only [Category.assoc]
    rw [homologyπ_naturality_assoc]
    erw [homologyπ_extendHomologyIso_hom_assoc]
    erw [isoHomologyπ_hom_inv_id_assoc]
    erw [extendCyclesIso_hom_iCycles, cyclesMap_i_assoc,
      singleObjCyclesSelfIso_inv_iCycles_assoc, R.ι'_f_zero]
    dsimp only [LN, LZ]
    simp only [InjectiveResolution.cochainComplexXIso, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      CochainComplex.single₀ObjXSelf, Iso.refl_inv, Category.id_comp]
    exact (Category.id_comp (R.ι.f 0)).symm
  calc
    _ = (singleObjHomologySelfIso (.up ℤ) 0 X).inv ≫ homologyMap R.ι' 0 ≫
        (LN.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ)) rfl).hom := by
      rw [reassoc_of% hq, reassoc_of% (zeroReadback_single_quotient_fac X)]
      rfl
    _ = _ := hz

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (extendMapG extendMapG_f)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso mapExtendIso mapExtendComponent)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_mapped_resolution_tail
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] {X : A} (R : InjectiveResolution X) :
    let J := exactMappedInjectiveResolution F R
    let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
    let H := DerivedCategory.Plus.homologyFunctor B 0
    H.map (DerivedCategory.Plus.Q.map d.hom) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app
        (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≫
      (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex =
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J) ≫
      (extendReadNatIsoReadback B 0).hom.app J.cocomplex := by
  intro J d H
  let N : CochainComplex B ℕ :=
    (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let K : CochainComplex B ℤ := N.extend ComplexShape.embeddingUpNat
  let L : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex
  let a : K ⟶ L := d.hom.hom
  let b : L ⟶ K := (extendPushNatIso F).hom.app R.cocomplex
  let u : K ⟶ K := a ≫ b
  let e₀ : L.X 0 ≅ K.X 0 := mapExtendComponent F R.cocomplex (.ofNat 0)
  have hu₀ : u.f 0 = 𝟙 (K.X 0) := by
    change (mapExtendIso F R.cocomplex).inv.f 0 ≫
      (extendMapG F ComplexShape.embeddingUpNat
        (𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex))).f 0 = 𝟙 (K.X 0)
    erw [extendMapG_f F ComplexShape.embeddingUpNat _ (i := 0) rfl]
    erw [HomologicalComplex.id_f, Category.id_comp]
    change e₀.inv ≫ e₀.hom = 𝟙 (K.X 0)
    exact e₀.inv_hom_id
  have huC : cyclesMap u 0 = 𝟙 (K.cycles 0) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [cyclesMap_i, hu₀, Category.comp_id, Category.id_comp]
  have huH : homologyMap u 0 = 𝟙 (K.homology 0) := by
    apply (cancel_epi (K.homologyπ 0)).mp
    rw [homologyπ_naturality, huC, Category.id_comp, Category.comp_id]
  have hH : homologyMap a 0 ≫ homologyMap b 0 = 𝟙 (K.homology 0) := by
    rw [← homologyMap_comp]
    exact huH
  have hn := (cochainPlusHomologyNatIsoReadback B 0).hom.naturality d.hom
  change H.map (DerivedCategory.Plus.Q.map d.hom) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app
        (F.mapCochainComplexPlus.obj (resolutionPlus R)) =
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J) ≫
      homologyMap a 0 at hn
  have hp : (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex =
      homologyMap b 0 ≫ (extendReadNatIsoReadback B 0).hom.app J.cocomplex := by
    change (𝟙 _ ≫ homologyMap b 0 ≫ 𝟙 _ ≫
      (extendReadNatIsoReadback B 0).hom.app N) = _
    simp only [Category.id_comp, Category.comp_id] <;> rfl
  rw [reassoc_of% hn, hp]
  rw [reassoc_of% hH]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.PoincareDuality.TraceFK

theorem rightDerivedZero_augmentation_homology
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] {X : A} (R : InjectiveResolution X) :
    let a := (singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app X ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι
    (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (F.obj X)).inv ≫
      homologyMap a 0 =
    R.toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex)).hom := by
  intro a
  let S := (single B (ComplexShape.up ℕ) 0).obj (F.obj X)
  let M := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  apply (cancel_mono (CochainComplex.isoHomologyπ₀ M).inv).mp
  rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality]
  rw [← singleObjCyclesSelfIso_inv_homologyπ]
  change ((singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (F.obj X)).inv ≫
      (CochainComplex.isoHomologyπ₀ S).hom) ≫
        ((CochainComplex.isoHomologyπ₀ S).inv ≫ cyclesMap a 0) =
    (R.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ M).hom) ≫
      (CochainComplex.isoHomologyπ₀ M).inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (M.iCycles 0)).mp
  rw [Category.assoc, cyclesMap_i, R.toRightDerivedZero'_comp_iCycles F]
  erw [← Category.assoc, singleObjCyclesSelfIso_inv_iCycles]
  have hcoeff := singleZero_coefficient_transport F X (Y := M.X 0) (F.map (R.ι.f 0))
  set_option backward.isDefEq.respectTransparency false in
    simpa only [a, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Category.assoc] using hcoeff

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem derivedPushReadbackIso_zero_exact_fac
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] {X : A} (R : InjectiveResolution X) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    (derivedPushReadbackIso F R 0).hom =
      H.map ((rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
        (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X) ≫
      R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom := by
  intro H c
  let J := exactMappedInjectiveResolution F R
  let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
    ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
  let a := (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
    (exactPlusSingleNatIso F 0).hom.app X
  let bJ : H.obj (DerivedCategory.Plus.Q.obj (resolutionPlus J)) ⟶
      J.cochainComplex.homology 0 :=
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J)
  let eJ : J.cochainComplex.homology 0 ⟶ J.cocomplex.homology 0 :=
    (extendReadNatIsoReadback B 0).hom.app J.cocomplex
  have ha := rightDerivedExactSingle_resolution_fac F R
  have hD : (derivedPushReadbackIso F R 0).hom =
      H.map (derivedPushResolutionIso F R).hom ≫
        (cochainPlusHomologyNatIsoReadback B 0).hom.app
          (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≫
        (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex := rfl
  have haH : H.map (derivedPushResolutionIso F R).hom =
      H.map a ≫ H.map (toResolutionPlus J) ≫ H.map (DerivedCategory.Plus.Q.map d.hom) := by
    have hh := congrArg H.map ha
    simpa only [a, J, d, CategoryTheory.Functor.map_comp, Category.assoc] using hh.symm
  have ht := zeroReadback_mapped_resolution_tail F R
  have hJ : c.inv.app (F.obj X) ≫ H.map (toResolutionPlus J) ≫ bJ ≫ eJ =
      (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 :=
    zeroReadback_resolution_augmentation J
  have hJN : H.map (toResolutionPlus J) ≫ bJ ≫ eJ =
      c.hom.app (F.obj X) ≫
        (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 := by
    have hh := congrArg (c.hom.app (F.obj X) ≫ ·) hJ
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using hh
  have hN : (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 =
      R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom := by
    simpa only [J, exactMappedInjectiveResolution] using
      (rightDerivedZero_augmentation_homology F R)
  calc
    _ = H.map a ≫ H.map (toResolutionPlus J) ≫ bJ ≫ eJ := by
      rw [hD, haH]
      simp only [Category.assoc]
      rw [ht]
    _ = H.map a ≫ c.hom.app (F.obj X) ≫
        (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 := by
      rw [hJN]
    _ = _ := congrArg (fun v => H.map a ≫ c.hom.app (F.obj X) ≫ v) hN

theorem rightDerivedPlusReadNatIso_zero_exact
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] (X : A) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let S := DerivedCategory.Plus.singleFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    H.map ((rightDerivedExactNatIso F).hom.app (S.obj X) ≫
      (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X) =
      (rightDerivedPlusReadNatIso F 0).hom.app X ≫
        F.rightDerivedZeroIsoSelf.hom.app X := by
  intro H S c
  let R := injectiveResolution X
  let a := H.map ((rightDerivedExactNatIso F).hom.app (S.obj X) ≫
    (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X)
  have hframe := derivedPushReadbackIso_zero_exact_fac F R
  have hunit := R.toRightDerivedZero_eq F
  change a = ((derivedPushReadbackIso F R 0).hom ≫ (R.isoRightDerivedObj F 0).inv) ≫
    F.rightDerivedZeroIsoSelf.hom.app X
  rw [hframe]
  symm
  calc
    _ = a ≫ (R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom ≫
        (R.isoRightDerivedObj F 0).inv) ≫ F.rightDerivedZeroIsoSelf.hom.app X := by
      simp only [a, H, S, c, Category.assoc]
    _ = a ≫ F.toRightDerivedZero.app X ≫ F.rightDerivedZeroIsoSelf.hom.app X := by
      rw [← hunit]
    _ = a := by
      exact (congrArg (a ≫ ·) (F.rightDerivedZeroIsoSelf_inv_hom_id_app X)).trans
        (Category.comp_id a)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
set_option Elab.async false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Homological (exactPlusSingle_homology)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma fin3 {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (g : X₁ ⟶ X₄) (s : X₄ ⟶ X₃) (m : X₀ ⟶ X₄) (hm : m = a ≫ g) (h : g ≫ s = b ≫ c) :
    𝟙 X₀ ≫ a ≫ b ≫ c = m ≫ s := by
  subst hm
  rw [Category.id_comp, Category.assoc, h]

set_option backward.isDefEq.respectTransparency.types false in
private lemma thetaZero {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (Λ : SmallEtaleAbelianSheaf U) :
    (shriekHigherNatIso i r (2 * 0)).hom.app Λ ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj Λ) =
      (Hp _ ((2 * 0 : ℕ) : ℤ)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (sH ((2 * 0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
        ((smallEtalePushforward r).obj ((shriek i).obj Λ)) := by
  have : (smallEtalePushforward r).PreservesInjectiveObjects :=
    ⟨fun {_} _ ↦ WeilConjectures.TraceFormula.Proj.injective_pushforward r _⟩
  have h2 : (higherDirectImageRightDerivedNatIso r (2 * 0)).inv.app ((shriek i).obj Λ) ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj Λ) =
      (smallEtalePushforward r).rightDerivedZeroIsoSelf.hom.app ((shriek i).obj Λ) := by
    simp [higherDirectImageRightDerivedNatIso]
  have h3 := rightDerivedPlusReadNatIso_zero_exact (smallEtalePushforward r) ((shriek i).obj Λ)
  simp only [shriekHigherNatIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.id_comp, Category.assoc, Functor.comp_map]
  erw [h2]
  exact fin3 _ _ _ _ _ _ (Functor.map_comp _ _ _) h3

private lemma eq_comp_inv {𝒞 : Type*} [Category* 𝒞] {A B C : 𝒞} (θ : A ⟶ B) (z : B ≅ C) (m : A ⟶ C)
    (h : θ ≫ z.hom = m) : θ = m ≫ z.inv := by
  rw [← h, Category.assoc, z.hom_inv_id, Category.comp_id]

private lemma chaseD {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ : 𝒞}
    (lhsH : X₀ ⟶ X₂) (hc : X₀ ⟶ X₁) (hSw : X₁ ⟶ X₂) (sX : X₁ ⟶ X₀) (w : X₀ ⟶ X₄) (sY : X₂ ⟶ X₄)
    (rhsH : X₀ ⟶ X₂) (hK : X₀ ⟶ X₅) (he : X₅ ⟶ X₆) (hSz : X₆ ⟶ X₂) (sR : X₆ ⟶ X₇) (eHB : X₅ ⟶ X₈)
    (ks : X₈ ⟶ X₇) (kz : X₇ ⟶ X₄) (eHX : X₀ ⟶ X₉) (kHφ : X₉ ⟶ X₈) (kθ : X₉ ⟶ X₄)
    (hm1 : lhsH = hc ≫ hSw) (hm2 : rhsH = hK ≫ he ≫ hSz)
    (f1 : hc ≫ sX = 𝟙 _) (f2 : hSw ≫ sY = sX ≫ w) (f3 : he ≫ sR = eHB ≫ ks) (f4 : hSz ≫ sY = sR ≫ kz)
    (f5 : hK ≫ eHB = eHX ≫ kHφ) (f6 : w = eHX ≫ kθ) (f7 : kθ = (kHφ ≫ ks) ≫ kz) :
    lhsH ≫ sY = rhsH ≫ sY := by
  subst hm1 hm2 f6 f7
  simp only [Category.assoc] at f2 ⊢
  rw [f2, reassoc_of% f1, f4, reassoc_of% f3, reassoc_of% f5]

set_option backward.isDefEq.respectTransparency.types false in
private lemma concentratedRead (ℓ : ℕ) [Fact ℓ.Prime] {U M Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (ν : ℕ) :
    let E' := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let Λ := (CurveTr.Dsh ℓ U).obj ν
    (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ)) =
    (pullPlus (shriek k)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (exactPlusSingleNatIso (shriek k) 0).hom.app ((smallEtalePushforward r).obj ((shriek i).obj Λ)) ≫
      (Sp _ 0).map ((shriek k).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj Λ))) := by
  dsimp only
  have : ∀ x : ℕ, (((constantLevelComplex ℓ U ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
  have : ∀ x : ℕ, (((constantLevelComplex ℓ U ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
  have hθ := thetaZero i r ((CurveTr.Dsh ℓ U).obj ν)
  have hθ' := eq_comp_inv _ ((higherDirectImageZeroIso r).app ((shriek i).obj ((CurveTr.Dsh ℓ U).obj ν))) _ hθ
  have f7 := (congrArg (shriek k).map hθ').trans
    ((Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (Functor.map_comp _ _ _)))
  have f1 := concentratedDiagramIso_homology_fac_zero ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)) ν
  have f2 := (sH (0 : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Q)).hom.naturality
    ((exactPlusHomologyNatIso (shriek k) 0).hom.app ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r).obj ν) ≫ (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν)))
  have f3 := exactPlusSingle_homology (shriek k) 0 ((smallEtalePushforward r).obj ((shriek i).obj ((CurveTr.Dsh ℓ U).obj ν)))
  have f4 := (sH (0 : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Q)).hom.naturality
    ((shriek k).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj ((CurveTr.Dsh ℓ U).obj ν))))
  have f5 := (exactPlusHomologyNatIso (shriek k) 0).hom.naturality ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app ((CurveTr.Dsh ℓ U).obj ν)) ≫
    (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj ((CurveTr.Dsh ℓ U).obj ν))) ≫
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj ((CurveTr.Dsh ℓ U).obj ν)))
  simp only [Functor.comp_map, Functor.id_map] at f2 f4 f5
  apply homology_ext_concentrated_zero
  rw [← cancel_mono ((sH (0 : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Q)).hom.app _)]
  exact chaseD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Functor.map_comp _ _ _)
    ((Functor.map_comp _ _ _).trans (congrArg _ (Functor.map_comp _ _ _))) f1 f2 f3 f4 f5 rfl f7

private theorem cde_ki {𝒜 𝒞 ℬ ℰ : Type*} [Category* 𝒜] [Category* 𝒞] [Category* ℬ] [Category* ℰ]
    {J : 𝒜 ⥤ 𝒞} {S : ℬ ⥤ 𝒞} {J! : ℰ ⥤ ℬ}
    {A₀ A₁ A₂ A₃ A₄ : 𝒜} {E₀ E₁ E₂ : ℰ} {B₀ B₁ B₃ : ℬ}
    {spi : A₀ ⟶ A₄} {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₄}
    {conc : J.obj A₀ ⟶ S.obj B₀} {e1 : B₀ ⟶ B₁} {e2 : B₁ ⟶ J!.obj E₀} {θ : J!.obj E₀ ⟶ B₃}
    {h : E₀ ⟶ E₁} {ψ0 : E₁ ⟶ E₂} {g : J!.obj E₂ ⟶ B₃} {hinv : E₁ ⟶ E₀}
    {ε' : J.obj A₃ ⟶ S.obj (J!.obj E₁)} {εΛ : J.obj A₄ ⟶ S.obj (J!.obj E₂)}
    (hcdi : spi = a ≫ b ≫ c ≫ d) (hcds : θ = J!.map (h ≫ ψ0) ≫ g) (hi : hinv ≫ h = 𝟙 _)
    (hcr : conc ≫ S.map (e1 ≫ e2) = J.map (a ≫ b ≫ c) ≫ ε' ≫ S.map (J!.map hinv))
    (hnat : J.map d ≫ εΛ = ε' ≫ S.map (J!.map ψ0)) :
    J.map spi ≫ εΛ ≫ S.map g = conc ≫ S.map (e1 ≫ e2 ≫ θ) := by
  subst hcdi hcds
  have hS : S.map (J!.map hinv) ≫ S.map (J!.map h) = 𝟙 _ := by
    rw [← S.map_comp, ← J!.map_comp, hi, J!.map_id, S.map_id]
  simp only [Functor.map_comp, Category.assoc] at hcr hnat ⊢
  rw [reassoc_of% hcr, reassoc_of% hnat, reassoc_of% hS]

private theorem rte_cancel {ℰ ℬ : Type*} [Category* ℰ] [Category* ℬ] (J : ℰ ⥤ ℬ) {E₀ E₂ : ℰ} {B : ℬ}
    (f : E₀ ⟶ E₂) (finv : E₂ ⟶ E₀) (hf : f ≫ finv = 𝟙 _) (θ : J.obj E₀ ⟶ B) :
    θ = J.map f ≫ J.map finv ≫ θ := by
  rw [← J.map_comp_assoc, hf, J.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

/-- Key identity in $D^+(Q)$ for the dominated square -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (ν : ℕ) :
    let E' := constantLevelComplex ℓ X ⋙ lerayShriekAb (𝟙 X) (𝟙 X)
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ (𝟙 X) (𝟙 X) k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ (𝟙 X) (𝟙 X) k
    let Λ := (CurveTr.Dsh ℓ X).obj ν
    (pullPlus (shriek k)).map ((Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫
          Functor.leftUnitor _ ≪≫ pushIdPlus X).hom.app ((Sp _ 0).obj Λ)) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app Λ ≫
        (Sp _ 0).map ((shriek k).map ((shriekIdIso X).inv.app Λ ≫
            (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj Λ) ≫
            (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj Λ)) ≫
          (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app Λ) =
      (concentratedDiagramIso L 0).hom.app ν ≫
        (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
          (shriek k).map ((shriekHigherNatIso (𝟙 X) (𝟙 X) (2 * 0)).hom.app Λ) ≫
          (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app Λ) := by
  dsimp only
  have hcdi := shriekPushId_single X 0 ((CurveTr.Dsh ℓ X).obj ν)
  have hcds := rte_cancel (shriek k)
    ((higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫ (shriekIdIso X).hom.app ((CurveTr.Dsh ℓ X).obj ν))
    ((shriekIdIso X).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫ (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)))
    (by simp) ((sq10Exchange (𝟙 X) u (𝟙 X) a k H).app ((CurveTr.Dsh ℓ X).obj ν))
  have hcr := concentratedRead ℓ (𝟙 X) (𝟙 X) k ν
  have hnat := (exactPlusSingleNatIso (shriek k) 0).hom.naturality
    ((smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫ (shriekIdIso X).hom.app ((CurveTr.Dsh ℓ X).obj ν))
  simp only [Functor.comp_map, Functor.id_obj] at hnat
  exact cde_ki (J := pullPlus (shriek k)) (S := Sp _ 0) (J! := shriek k) hcdi hcds
    (Iso.inv_hom_id_app (higherDirectImageZeroIso (𝟙 X)) ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν))) hcr hnat

end WeilConjectures.Etale
end

end
