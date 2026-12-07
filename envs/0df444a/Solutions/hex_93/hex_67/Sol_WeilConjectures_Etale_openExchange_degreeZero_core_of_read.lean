-- Prove2me | solution 1 for WeilConjectures.Etale.openExchange_degreeZero_core_of_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T19:01:38.101769+00:00
-- url     : https://prove2.me/submissions/4b4bcd9b-6756-4ad2-9e68-37b2f6d96989

import Mathlib
import Definitions.hex_4c.hex_d8.Def_WeilConjectures_Etale_OpenExchangeDegreeZeroCoreDefs
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_8b.hex_ab.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isLE
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Theorems.hex_b0.hex_d1.Thm_WeilConjectures_Etale_openProperRestrictIso_zero
import Theorems.hex_a2.hex_d2.Thm_WeilConjectures_Homological_exactDerivedAdjunction_counit_Q
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
import Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.sq10dShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openExchange_degreeZero_core_of_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Homological (exactDerivedAdjunction_counit_Q mapDerivedCategorySingleFunctor_hom_app exactPlusSingleNatIso_hom_iota)
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Abstrait

private lemma counit_chase {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}
    (a : L ⊣ R) {Y Z : B} (e : Y ≅ Z) {W : A} (e' : W ≅ R.obj Z) {V : B} (e'' : V ≅ L.obj (R.obj Z)) :
    a.counit.app Y = L.map (R.map e.hom ≫ e'.inv) ≫ (L.map e'.hom ≫ e''.inv) ≫ e''.hom ≫ a.counit.app Z ≫ e.inv := by
  have h := a.counit.naturality e.hom
  simp only [Functor.comp_map, Functor.id_map] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← L.map_comp_assoc, Category.assoc, e'.inv_hom_id, Category.comp_id, reassoc_of% h, e.hom_inv_id,
    Category.comp_id]

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

set_option backward.isDefEq.respectTransparency.types false in
private lemma counit_single (a : L ⊣ R) (n : ℤ) (Z : B) :
    (exactDerivedAdjunction a).counit.app ((DerivedCategory.singleFunctor B n).obj Z) =
      L.mapDerivedCategory.map ((R.mapDerivedCategorySingleFunctor n).hom.app Z) ≫
        (L.mapDerivedCategorySingleFunctor n).hom.app (R.obj Z) ≫
        (DerivedCategory.singleFunctor B n).map (a.counit.app Z) := by
  let S := (HomologicalComplex.single B (ComplexShape.up ℤ) n).obj Z
  have hc := exactDerivedAdjunction_counit_Q a S
  have hn := L.mapDerivedCategoryFactors.hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.up ℤ) n).hom.app Z)
  simp only [Functor.comp_map] at hn
  rw [mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app]
  change (exactDerivedAdjunction a).counit.app (DerivedCategory.Q.obj S) =
    L.mapDerivedCategory.map (R.mapDerivedCategoryFactors.hom.app S ≫ DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.up ℤ) n).hom.app Z)) ≫
      (L.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj (R.obj Z)) ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℤ) n).hom.app
        (R.obj Z))) ≫
      DerivedCategory.Q.map ((HomologicalComplex.single B (ComplexShape.up ℤ) n).map (a.counit.app Z))
  rw [hc, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  erw [reassoc_of% hn]
  congr 1
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 1
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Functor.mapHomologicalComplex_map_f]
  exact counit_chase a _ _ _

end Abstrait

set_option backward.isDefEq.respectTransparency.types false in
private lemma openCounit_single {Y Q : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (Z : SmallEtaleAbelianSheaf Q) :
    (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app ((Sp _ 0).obj Z) =
      (pullPlus (shriek k)).map ((exactPlusSingleNatIso (restr k) 0).hom.app Z) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app ((restr k).obj Z) ≫
        (Sp _ 0).map ((shriekAdj k).counit.app Z) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hε : DerivedCategory.Plus.ι.map
      ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app ((Sp _ 0).obj Z)) =
      (exactDerivedAdjunction (shriekAdj k)).counit.app (DerivedCategory.Plus.ι.obj ((Sp _ 0).obj Z)) := by
    unfold WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    change 𝟙 _ ≫ (shriek k).mapDerivedCategory.map (𝟙 _) ≫
      (exactDerivedAdjunction (shriekAdj k)).counit.app _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  have hp : DerivedCategory.Plus.ι.map ((pullPlus (shriek k)).map
      ((exactPlusSingleNatIso (restr k) 0).hom.app Z)) =
      (shriek k).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((exactPlusSingleNatIso (restr k) 0).hom.app Z)) := rfl
  rw [Functor.map_comp, Functor.map_comp, hε, hp, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]
  exact counit_single (shriekAdj k) 0 Z

private lemma solve6 {𝒞 : Type*} [Category* 𝒞] {A B C D E : 𝒞} (o : A ⟶ B) (oinv : B ⟶ A) (φ : B ⟶ C)
    (Rbu : A ⟶ D) (eR : D ⟶ E) (s₁ : E ⟶ C) (s₂ : C ⟶ E) (ho : oinv ≫ o = 𝟙 _) (hs : s₁ ≫ s₂ = 𝟙 _)
    (h : o ≫ φ = Rbu ≫ eR ≫ s₁) : oinv ≫ Rbu ≫ eR = φ ≫ s₂ := by
  rw [← Category.comp_id eR, ← hs, ← reassoc_of% h, reassoc_of% ho]

private lemma chaseMain {𝒞 : Type*} [Category* 𝒞]
    {P₀ P₁ P₂ P₃ P₄ P₆ P₇ P₈ P₉ P₁₀ P₁₁ P₁₂ : 𝒞}
    (a : P₀ ⟶ P₁) (ci : P₁ ⟶ P₂) (ch : P₂ ⟶ P₁) (b : P₁ ⟶ P₀) (u : P₀ ⟶ P₃) (cdi : P₂ ⟶ P₄)
    (Sw : P₄ ⟶ P₃) (Sw1 : P₄ ⟶ P₁₂) (Sw2 : P₁₂ ⟶ P₃) (kl : P₂ ⟶ P₆) (εX : P₆ ⟶ P₁)
    (KRbu : P₆ ⟶ P₇) (εZ : P₇ ⟶ P₃) (KeR : P₇ ⟶ P₈) (eK : P₈ ⟶ P₉) (Sε : P₉ ⟶ P₃)
    (KoRe : P₂ ⟶ P₈) (KφS : P₂ ⟶ P₈) (Kφ : P₂ ⟶ P₁₀) (KS' : P₁₀ ⟶ P₈) (eKr : P₁₀ ⟶ P₁₁)
    (Skg : P₁₁ ⟶ P₉) (Skz : P₁₁ ⟶ P₁₂) (Sks : P₁₂ ⟶ P₉) (Sw2' : P₁₂ ⟶ P₃)
    (hSw : Sw = Sw1 ≫ Sw2) (m1 : ch = kl ≫ εX) (m2 : ci ≫ ch = 𝟙 _) (m3 : a ≫ b = 𝟙 _)
    (m4 : KRbu ≫ εZ = εX ≫ b ≫ u) (m5 : εZ = KeR ≫ eK ≫ Sε)
    (hs1 : KoRe = kl ≫ KRbu ≫ KeR) (hs2 : KφS = Kφ ≫ KS') (h6 : KoRe = KφS)
    (m7 : cdi ≫ Sw1 = Kφ ≫ eKr ≫ Skz) (m8 : Sw2 = Sw2') (hs4 : Sw2' = Sks ≫ Sε)
    (m9 : KS' ≫ eK = eKr ≫ Skg) (hs3 : Skg = Skz ≫ Sks) :
    a ≫ ci ≫ cdi ≫ Sw = u := by
  have hT : cdi ≫ Sw = ch ≫ b ≫ u := by
    rw [hSw, m8, hs4, reassoc_of% m7, ← reassoc_of% hs3, ← reassoc_of% m9, ← reassoc_of% hs2, ← h6, hs1, m1]
    simp only [Category.assoc]
    rw [← m4, m5]
  rw [hT, reassoc_of% m2, reassoc_of% m3]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The open–proper exchange in degree zero, core identity, given the concentrated reading -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p] (hpP : LocallyProjective K p)
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) (ν : ℕ) :
    let E' := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let Λ := (CurveTr.Dsh ℓ U).obj ν
    let F := (shriek (i ≫ t)).obj Λ
    ((concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ)) =
    (pullPlus (shriek k)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (exactPlusSingleNatIso (shriek k) 0).hom.app ((smallEtalePushforward r).obj ((shriek i).obj Λ)) ≫
      (Sp _ 0).map ((shriek k).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj Λ)))) →
    (derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app Λ) ≫
      (lerayOpenExchangeNatIso t r p hpP k H i (constantLevelComplex ℓ U)
        (constantLevelComplex_isLevel ℓ U)).inv.app ν ≫
      (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ) ≫ (sq10Exchange i t r p k H).app Λ) =
    (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj F) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app F := by
  intro E' L Λ F hR
  have hch : (lerayOpenExchangeNatIso t r p hpP k H i (constantLevelComplex ℓ U)
      (constantLevelComplex_isLevel ℓ U)).hom.app ν =
      (pullPlus (shriek k)).map ((WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict t r p k H i).inv.app
        ((Sp _ 0).obj Λ)) ≫
      (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app
        ((lerayShriekAb (i ≫ t) p).obj ((Sp _ 0).obj Λ)) := by
    simp [lerayOpenExchangeNatIso, openShriekCounitNatIso]
    rfl
  let G := (shriek i).obj Λ
  let Z := (smallEtalePushforward p).obj F
  let b := (derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).hom.app Λ)
  let u := (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj F) ≫
    (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app F
  let c := lerayOpenExchangeNatIso t r p hpP k H i (constantLevelComplex ℓ U) (constantLevelComplex_isLevel ℓ U)
  have m2 := c.inv_hom_id_app ν
  have m3 : (derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app Λ) ≫ b = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have m4 := (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.naturality (b ≫ u)
  simp only [Functor.comp_map, Functor.id_map] at m4
  have m5 := openCounit_single k Z
  have hc0 := openProperRestrictIso_zero i t r p k H Λ
  have hs : (Sp (SmallEtaleAbelianSheaf Y) 0).map ((sq10Restrict i t r p k H).inv.app Λ ≫
        (higherDirectImageZeroIso r).hom.app G) ≫
      (Sp (SmallEtaleAbelianSheaf Y) 0).map ((higherDirectImageZeroIso r).inv.app G ≫
        (sq10Restrict i t r p k H).hom.app Λ) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]; simp
  have ho : (WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict t r p k H i).inv.app ((Sp _ 0).obj Λ) ≫
      (WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict t r p k H i).hom.app ((Sp _ 0).obj Λ) = 𝟙 _ :=
    Iso.inv_hom_id_app _ _
  have h6 := congrArg (pullPlus (shriek k)).map (solve6 _ _ _ _ _ _ _ ho hs hc0)
  have m7 := hR
  have m8 : (Sp (SmallEtaleAbelianSheaf Q) 0).map ((sq10Exchange i t r p k H).app Λ) =
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((shriek k).map ((sq10Restrict i t r p k H).hom.app Λ) ≫
        (shriekAdj k).counit.app Z) := by
    congr 1
  have m9 := (exactPlusSingleNatIso (shriek k) 0).hom.naturality
    ((higherDirectImageZeroIso r).inv.app G ≫ (sq10Restrict i t r p k H).hom.app Λ)
  simp only [Functor.comp_map] at m9
  exact chaseMain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((congrArg _ (Category.assoc _ _ _).symm).trans (CategoryTheory.Functor.map_comp _ _ _)) hch m2 m3 m4 m5
    ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg _ (CategoryTheory.Functor.map_comp _ _ _)))
    (CategoryTheory.Functor.map_comp _ _ _) h6 m7 m8 (CategoryTheory.Functor.map_comp _ _ _) m9
    ((congrArg _ (CategoryTheory.Functor.map_comp _ _ _)).trans (CategoryTheory.Functor.map_comp _ _ _))

end WeilConjectures.Etale
end

end
