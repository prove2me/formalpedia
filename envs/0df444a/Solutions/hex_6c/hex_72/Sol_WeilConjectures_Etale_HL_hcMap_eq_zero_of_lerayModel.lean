-- Prove2me | solution 1 for WeilConjectures.Etale.HL.hcMap_eq_zero_of_lerayModel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:37.425885+00:00
-- url     : https://prove2.me/submissions/d01c2cf5-f90a-44b9-8d76-1395125dff3b

import Mathlib
import Definitions.hex_62.hex_73.Def_CategoryTheory_Adjunction_DerivedHomEquivOfExactLeftAdjoint
import Definitions.hex_55.hex_09.Def_WeilConjectures_HcMapEqZeroOfLerayModelDefs
import Definitions.hex_0c.hex_17.Def_WeilConjectures_PoincareDuality_FundSuccLerayModelHeavy
import Theorems.hex_cc.hex_4b.Thm_AlgebraicGeometry_exists_finite_proper_normalization_compactification
import Theorems.hex_a9.hex_24.Thm_WeilConjectures_PoincareDuality_FundSucc_shriek_shriekGenMap_iso
import Theorems.hex_8d.hex_1f.Thm_WeilConjectures_PoincareDuality_hcMap_transport
import Theorems.hex_0c.hex_39.Thm_WeilConjectures_Etale_shriek_generator_leray_level_diagram
import Theorems.hex_c9.hex_09.Thm_WeilConjectures_Etale_shriek_generator_level_object

attribute [local instance] hlCShriekExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HL.hcMap_eq_zero_of_lerayModel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u v w u1 v1 w1

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)
open WeilConjectures.Etale (const)

section General

variable {C : Type u} {D : Type u1} [Category.{v} C] [Category.{v1} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w1} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EnoughInjectives D]

theorem CategoryTheory.Adjunction.derivedHomEquiv_of_exact_leftAdjoint_naturality
    (adj : F ⊣ G) (K : DerivedCategory.Plus C)
    {L L1 : DerivedCategory.Plus D} (a : (pullPlus F).obj K ⟶ L) (b : L ⟶ L1) :
    adj.derivedHomEquiv_of_exact_leftAdjoint K L1 (a ≫ b) =
      adj.derivedHomEquiv_of_exact_leftAdjoint K L a ≫
        G.rightDerivedFunctorPlus.map b := by
  exact (WeilConjectures.Homological.exactLeftDerivedRightAdjunction adj).homEquiv_naturality_right a b

end General

section Comparison

variable {C : Type u} {D : Type u1} [Category.{v} C] [Category.{v1} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w1} D]

end Comparison

section Etale

end Etale
end

end

section

set_option autoImplicit false

universe w
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.FundSucc (hcLerayH)
open WeilConjectures.TraceFormula.Additivity (mapPlus)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance hlCPushRightAdjoint {X S : Scheme.{0}} (f : X ⟶ S) :
    (smallEtalePushforward f).IsRightAdjoint :=
  (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint

local instance hlCPushAdditive {X S : Scheme.{0}} (f : X ⟶ S) :
    (smallEtalePushforward f).Additive :=
  CategoryTheory.Functor.additive_of_preserves_binary_products _

namespace WeilConjectures.Etale.HL.Comp

open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)

section Kill

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]

theorem kill_conj {U V V₀ V₁ V' : 𝒞} {φ : V₀ ⟶ V₁}
    (hφ : ∀ x : U ⟶ V₀, x ≫ φ = 0) (a : V ⟶ V₀) (b : V₁ ⟶ V') :
    ∀ x : U ⟶ V, x ≫ (a ≫ φ ≫ b) = 0 := by
  intro x
  rw [← Category.assoc, ← Category.assoc, hφ (x ≫ a), zero_comp]

theorem kill_iso {U U' V V' : 𝒞} {φ : V ⟶ V'} (e : U' ≅ U)
    (hφ : ∀ x : U ⟶ V, x ≫ φ = 0) : ∀ x : U' ⟶ V, x ≫ φ = 0 := by
  intro x
  calc x ≫ φ = e.hom ≫ ((e.inv ≫ x) ≫ φ) := by simp
    _ = 0 := by rw [hφ, comp_zero]

theorem kill_ofIso {𝒟 : Type*} [Category 𝒟] {P Q : 𝒟 ⥤ 𝒞} (α : P ≅ Q) {X Y : 𝒟} (ψ : X ⟶ Y)
    {U : 𝒞} (h : ∀ x : U ⟶ Q.obj X, x ≫ Q.map ψ = 0) : ∀ x : U ⟶ P.obj X, x ≫ P.map ψ = 0 := by
  intro x
  rw [← NatIso.naturality_2 α ψ]
  exact kill_conj h _ _ x

theorem kill_map_full {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] (Φ : 𝒟 ⥤ 𝒞) [Φ.Full]
    [Φ.PreservesZeroMorphisms] {U V V' : 𝒟} {φ : V ⟶ V'} (h : ∀ x : U ⟶ V, x ≫ φ = 0) :
    ∀ x : Φ.obj U ⟶ Φ.obj V, x ≫ Φ.map φ = 0 := by
  intro x
  obtain ⟨x₀, rfl⟩ := Φ.map_surjective x
  rw [← Φ.map_comp, h, Φ.map_zero]

theorem kill_of_map_faithful {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] (Φ : 𝒟 ⥤ 𝒞)
    [Φ.Faithful] [Φ.PreservesZeroMorphisms] {U V V' : 𝒟} {φ : V ⟶ V'}
    (h : ∀ x : Φ.obj U ⟶ Φ.obj V, x ≫ Φ.map φ = 0) : ∀ x : U ⟶ V, x ≫ φ = 0 := by
  intro x
  apply Φ.map_injective
  rw [Φ.map_comp, Φ.map_zero, h]

end Kill

theorem ext_kill_of_hom_kill {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [HasExt.{w} C] {Z A A' : C} (f : A ⟶ A') (r : ℕ)
    (h : ∀ y : ((DerivedCategory.singleFunctor C 0).obj Z)⟦-(r : ℤ)⟧ ⟶
      (DerivedCategory.singleFunctor C 0).obj A, y ≫ (DerivedCategory.singleFunctor C 0).map f = 0) :
    ∀ x : Ext.{w} Z A r, x.comp (Ext.mk₀ f) (add_zero r) = 0 := by
  have h1 := kill_map_full (shiftFunctor (DerivedCategory C) (r : ℤ)) h
  have h2 := kill_iso ((shiftFunctorCompIsoId (DerivedCategory C) (-(r : ℤ)) (r : ℤ)
    (by omega)).app ((DerivedCategory.singleFunctor C 0).obj Z)).symm h1
  intro x
  apply Ext.ext
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Ext.zero_hom]
  exact h2 x.hom

theorem ext_kill_conj {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {Z A A' A₀ A₁ : C}
    {φ : A₀ ⟶ A₁} (p : ℕ) (h : ∀ x : Ext.{w} Z A₀ p, x.comp (Ext.mk₀ φ) (add_zero p) = 0)
    (U : A ⟶ A₀) (V : A₁ ⟶ A') :
    ∀ x : Ext.{w} Z A p, x.comp (Ext.mk₀ (U ≫ φ ≫ V)) (add_zero p) = 0 := by
  intro x
  rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, h, Ext.zero_comp]

def singleMapPlusIso {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] (Φ : C₁ ⥤ C₂) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] :
    DerivedCategory.Plus.singleFunctor C₁ 0 ⋙ mapPlus Φ ≅
      Φ ⋙ DerivedCategory.Plus.singleFunctor C₂ 0 :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (WeilConjectures.TraceFormula.Additivity.mapPlusιIso Φ) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C₁ 0) _ ≪≫
      Φ.mapDerivedCategorySingleFunctor 0 ≪≫
      Functor.isoWhiskerLeft Φ (DerivedCategory.Plus.singleFunctorιIso C₂ 0).symm ≪≫
      (Functor.associator _ _ _).symm)

def plusSinglePullIso {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) (Z : C) :
    (pullPlus F).obj ((DerivedCategory.Plus.singleFunctor C n).obj Z) ≅
      (DerivedCategory.Plus.singleFunctor D n).obj (F.obj Z) :=
  DerivedCategory.Plus.ι.preimageIso
    ((pullPlusιIso F).app ((DerivedCategory.Plus.singleFunctor C n).obj Z) ≪≫
      F.mapDerivedCategory.mapIso ((DerivedCategory.Plus.singleFunctorιIso C n).app Z) ≪≫
      (F.mapDerivedCategorySingleFunctor n).app Z ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso D n).app (F.obj Z)).symm)

abbrev KK (X : Scheme.{0}) (r : ℕ) : DerivedCategory.Plus (SmallEtaleAbelianSheaf X) :=
  ((DerivedCategory.Plus.singleFunctor _ 0).obj (const X (AddCommGrpCat.of (ULift.{1} ℤ))))⟦-(r : ℤ)⟧

def ePull {X S : Scheme.{0}} (π : X ⟶ S) (r : ℕ) :
    (pullPlus (smallEtalePullback π)).obj (KK S r) ≅ KK X r :=
  ((pullPlus (smallEtalePullback π)).commShiftIso (-(r : ℤ))).app _ ≪≫
    (shiftFunctor _ (-(r : ℤ))).mapIso (plusSinglePullIso (smallEtalePullback π) 0 _ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso
        (WeilConjectures.Etale.pullback_integerConstant_canonicalIso π))

def eSource (X : Scheme.{0}) (r : ℕ) :
    DerivedCategory.Plus.ι.obj (KK X r) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (FundSucc.zSh X))⟦-(r : ℤ)⟧ :=
  (DerivedCategory.Plus.ι.commShiftIso (-(r : ℤ))).app _ ≪≫
    (shiftFunctor _ (-(r : ℤ))).mapIso ((DerivedCategory.Plus.singleFunctorιIso
      (SmallEtaleAbelianSheaf X) 0).app (const X (AddCommGrpCat.of (ULift.{1} ℤ))))

section Adj

variable {X S : Scheme.{0}} (π : X ⟶ S)

theorem adjEq_zero (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf S))
    (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (smallEtalePullbackPushforwardAdjunction π).derivedHomEquiv_of_exact_leftAdjoint K L 0 = 0 := by
  have : (smallEtalePushforward π).rightDerivedFunctorPlus.IsRightAdjoint :=
    (WeilConjectures.Homological.exactLeftDerivedRightAdjunction
      (smallEtalePullbackPushforwardAdjunction π)).isRightAdjoint
  have := (smallEtalePullbackPushforwardAdjunction π).derivedHomEquiv_of_exact_leftAdjoint_naturality
    K (0 : (pullPlus (smallEtalePullback π)).obj K ⟶ L) (0 : L ⟶ L)
  rw [comp_zero] at this
  rw [this, Functor.map_zero, comp_zero]

theorem kill_push (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf S))
    {L L' : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)} (φ : L ⟶ L')
    (h : ∀ y : (pullPlus (smallEtalePullback π)).obj K ⟶ L, y ≫ φ = 0) :
    ∀ x : K ⟶ (smallEtalePushforward π).rightDerivedFunctorPlus.obj L,
      x ≫ (smallEtalePushforward π).rightDerivedFunctorPlus.map φ = 0 := by
  intro x
  obtain ⟨y, rfl⟩ :=
    ((smallEtalePullbackPushforwardAdjunction π).derivedHomEquiv_of_exact_leftAdjoint K L).surjective x
  rw [← (smallEtalePullbackPushforwardAdjunction π).derivedHomEquiv_of_exact_leftAdjoint_naturality,
    h, adjEq_zero]

theorem kill_pull (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf S))
    {L L' : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)} (φ : L ⟶ L')
    (h : ∀ x : K ⟶ (smallEtalePushforward π).rightDerivedFunctorPlus.obj L,
      x ≫ (smallEtalePushforward π).rightDerivedFunctorPlus.map φ = 0) :
    ∀ y : (pullPlus (smallEtalePullback π)).obj K ⟶ L, y ≫ φ = 0 := by
  intro y
  apply ((smallEtalePullbackPushforwardAdjunction π).derivedHomEquiv_of_exact_leftAdjoint K L').injective
  rw [(smallEtalePullbackPushforwardAdjunction π).derivedHomEquiv_of_exact_leftAdjoint_naturality,
    h, adjEq_zero]

end Adj

end WeilConjectures.Etale.HL.Comp

open WeilConjectures.Etale.HL.Comp in
open WeilConjectures WeilConjectures.Etale WeilConjectures.Etale.HL in

/-- Comparison: vanishing on the Leray model gives vanishing on compactly supported cohomology -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ)
    {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K g)
    [SmoothOfRelativeDimension (d + 1) (jCompl i ≫ g)]
    (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j]
    (W : Scheme.{0}) (h : W ⟶ V) [IsOpenImmersion h] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) (e : W ⟶ D.X) [IsOpenImmersion e]
    (q : Spec (.of B) ⟶ Spec (.of K)) [IsAffine W]
    (hfac : e ≫ D.f ≫ q = h ≫ j ≫ jCompl i ≫ g)
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : WeilConjectures.TraceFormula.Additivity.LocallyProjective K gS)
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (heS : eS ≫ jCompl iS ≫ gS = q) :
    let E : SmallEtaleAbelianSheaf W ⥤ DerivedCategory (SmallEtaleAbelianSheaf Sb) :=
      DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf W) 0 ⋙
        FundSucc.LC.lerayShriekAb e D.f ⋙ mapPlus (shriek (eS ≫ jCompl iS)) ⋙
          DerivedCategory.Plus.ι
    ∀ {W' : Scheme.{0}} (m : W' ⟶ W) [Etale m] (ν r : ℕ),
      (hcLerayH Sb r).map (E.map (shriekGenMap ℓ (𝟙 W) m ν)) = 0 →
        hcMap i (shriekGenMap ℓ (h ≫ j) m ν) r = 0 := by

  intro E W' m _ ν r hyp

  have : IsLocallyNoetherian Xb := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Xb := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Xb := {}
  have : CompactSpace (openCompl i).toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : QuasiCompact (jCompl i) := QuasiCompact.of_comp (jCompl i) g
  have : Smooth (jCompl i ≫ g) := SmoothOfRelativeDimension.smooth (d + 1) _
  have : IsSeparated (h ≫ j) := by
    have : IsSeparated ((h ≫ j) ≫ terminal.from _) := by
      rw [terminal.comp_from]; infer_instance
    exact IsSeparated.of_comp (h ≫ j) (terminal.from _)
  have : QuasiCompact (h ≫ j) := QuasiCompact.of_comp (h ≫ j) (jCompl i ≫ g)
  have : Smooth (((h ≫ j) ≫ jCompl i) ≫ g) := by
    rw [Category.assoc]; infer_instance
  obtain ⟨C, iW, c, hiW, hc, -, hfac1, -⟩ :=
    AlgebraicGeometry.exists_finite_proper_normalization_compactification (K := K) (h ≫ j)
      (jCompl i) g

  let Vo := iW.opensRange
  let iD := complι Vo
  have hsub : Set.range iW.base ⊆ Set.range (jCompl iD).base := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    change x ∉ Set.range iD.base
    rw [range_complι]
    exact fun hn ↦ hn (by simpa [Vo] using hx)
  let e' : W ⟶ (openCompl iD).toScheme := IsOpenImmersion.lift (jCompl iD) iW hsub
  have he' : e' ≫ jCompl iD = iW := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (e' ≫ jCompl iD) := by rw [he']; infer_instance
  have : IsOpenImmersion e' := IsOpenImmersion.of_comp e' (jCompl iD)
  have : IsIso e' := by
    rw [isIso_iff_isOpenImmersion_and_epi_base]
    refine ⟨inferInstance, (TopCat.epi_iff_surjective _).mpr fun y ↦ ?_⟩
    have hy : (jCompl iD).base y ∈ Set.range iW.base := by
      have : (jCompl iD).base y ∉ Set.range iD.base := y.2
      rw [range_complι] at this
      simpa [Vo] using this
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, (jCompl iD).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, he', hx]
  let jC := e' ≫ jCompl iD
  have : TopologicalSpace.NoetherianSpace W := by
    have : IsLocallyNoetherian W :=
      LocallyOfFiniteType.isLocallyNoetherian (h ≫ j ≫ jCompl i ≫ g)
    have : IsNoetherian W := {}
    infer_instance
  have hfacC : jC ≫ c ≫ g = e ≫ D.f ≫ eS ≫ jCompl iS ≫ gS := by
    calc jC ≫ c ≫ g = (iW ≫ c) ≫ g := by rw [show jC = iW from he', Category.assoc]
      _ = h ≫ j ≫ jCompl i ≫ g := by rw [hfac1]; simp only [Category.assoc]
      _ = e ≫ D.f ≫ q := hfac.symm
      _ = e ≫ D.f ≫ eS ≫ jCompl iS ≫ gS := by rw [heS]

  let P : ObjectProperty (SmallEtaleAbelianSheaf W) := fun X ↦
    ∃ (W'' : Scheme.{0}) (n : W'' ⟶ W) (_ : Etale n) (μ : ℕ), X = shriekGen ℓ n μ
  let Ed := P.ι ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf W) 0
  have hEd : FundSucc.LC.LerayLevelDiagram Ed := by
    rintro ⟨X, W'', n, hn, μ, rfl⟩
    obtain ⟨N, hN, L, ⟨α⟩⟩ := WeilConjectures.Etale.shriek_generator_leray_level_diagram ℓ n μ
    exact ⟨N, hN, L, ⟨eqToIso (WeilConjectures.Etale.shriek_generator_level_object ℓ n μ).symm ≪≫ α⟩⟩
  let ψ₀ := shriekGenMap ℓ (𝟙 W) m ν
  let X₀ : P.FullSubcategory := ⟨shriekGen ℓ (m ≫ 𝟙 W) ν, W', m ≫ 𝟙 W, inferInstance, ν, rfl⟩
  let X₁ : P.FullSubcategory := ⟨shriekGen ℓ (𝟙 W) ν, W, 𝟙 W, inferInstance, ν, rfl⟩
  let a : X₀ ⟶ X₁ := ObjectProperty.homMk ψ₀
  let Λ := FundSucc.lerayModelIso g hproj c jC D e gS iS hprojS eS hfacC Ed hEd

  have hD : ∀ x : ((DerivedCategory.singleFunctor _ 0).obj (FundSucc.zSh Sb))⟦-(r : ℤ)⟧ ⟶
      E.obj (shriekGen ℓ (m ≫ 𝟙 W) ν), x ≫ E.map ψ₀ = 0 :=
    fun x ↦ ConcreteCategory.congr_hom hyp x
  have hDι := kill_iso (eSource Sb r) hD
  have hP := kill_of_map_faithful DerivedCategory.Plus.ι hDι
  have hP' := kill_iso (ePull gS r) hP
  have hK₁ := kill_push gS (KK (Spec (.of K)) r) _ hP'
  have hK₂ : ∀ x : KK (Spec (.of K)) r ⟶ (Ed ⋙ FundSucc.LC.lerayShriekAb jC (c ≫ g)).obj X₀,
      x ≫ (Ed ⋙ FundSucc.LC.lerayShriekAb jC (c ≫ g)).map a = 0 :=
    kill_ofIso Λ a hK₁
  have hC₁ := kill_pull (c ≫ g) (KK (Spec (.of K)) r)
    ((mapPlus (shriek jC)).map ((DerivedCategory.Plus.singleFunctor _ 0).map ψ₀)) hK₂
  have hC₂ := kill_iso (ePull (c ≫ g) r).symm hC₁
  have hC₃ := kill_ofIso (singleMapPlusIso (shriek jC)).symm ψ₀ hC₂
  have hD₁ := kill_map_full DerivedCategory.Plus.ι hC₃
  have hD₂ := kill_ofIso (DerivedCategory.Plus.singleFunctorιIso _ 0).symm
    ((shriek jC).map ψ₀) hD₁
  have hD₃ := kill_iso (eSource C r).symm hD₂
  have hExt := ext_kill_of_hom_kill ((shriek jC).map ψ₀) r hD₃

  obtain ⟨I, J, hIJ⟩ := FundSucc.shriek_shriekGenMap_iso ℓ e' m ν
  let α := (shriekCompIso e' (jCompl iD)).symm
  have h₁ : shriekGenMap ℓ e' m ν = I.inv ≫ (shriek e').map ψ₀ ≫ J.inv := by
    rw [hIJ]; simp
  have hf : (shriek (jCompl iD)).map (shriekGenMap ℓ e' m ν) =
      ((shriek (jCompl iD)).map I.inv ≫ α.hom.app _) ≫ (shriek jC).map ψ₀ ≫
        (α.inv.app _ ≫ (shriek (jCompl iD)).map J.inv) := by
    have h₂ := NatIso.naturality_2 α ψ₀
    calc (shriek (jCompl iD)).map (shriekGenMap ℓ e' m ν) =
        (shriek (jCompl iD)).map I.inv ≫ (shriek e' ⋙ shriek (jCompl iD)).map ψ₀ ≫
          (shriek (jCompl iD)).map J.inv := by
          rw [h₁, Functor.map_comp, Functor.map_comp]; rfl
      _ = _ := by rw [← h₂]; simp only [Category.assoc]; rfl
  have H : hcMap iD (shriekGenMap ℓ e' m ν) r = 0 := by
    refine AddMonoidHom.ext fun x ↦ ?_
    have := ext_kill_conj r hExt ((shriek (jCompl iD)).map I.inv ≫ α.hom.app _)
      (α.inv.app _ ≫ (shriek (jCompl iD)).map J.inv) x
    rw [← hf] at this
    exact this
  have hf' : e' ≫ jCompl iD ≫ c = h ≫ j ≫ jCompl i := by
    rw [← Category.assoc, he', hfac1, Category.assoc]
  exact hcMap_transport ℓ i j h iD e' c hf' m ν r H
end

end
