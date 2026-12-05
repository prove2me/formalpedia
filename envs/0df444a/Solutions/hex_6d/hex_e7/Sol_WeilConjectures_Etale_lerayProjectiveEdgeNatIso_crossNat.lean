-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveEdgeNatIso_crossNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:19:57.515887+00:00
-- url     : https://prove2.me/submissions/34d3fd3b-aa8b-4064-a3f4-48c465fa83a2

import Mathlib
import Definitions.hex_47.hex_50.Def_WeilConjectures_Etale_LerayProjectiveCompositionNatIsoCrossNatDefs
import Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
import Theorems.hex_4e.hex_42.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_crossNat
import Theorems.hex_5e.hex_4c.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_hom_app
import Theorems.hex_f8.hex_37.Thm_WeilConjectures_Homological_pullPlus_isLE
import Theorems.hex_92.hex_a0.Thm_WeilConjectures_Homological_topKappa_naturality

attribute [local instance] WeilConjectures.Etale.bc5e10bShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveEdgeNatIso_crossNat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso lerayShriekAb LerayLevelDiagram lerayProjectiveCompositionNatIso lerayProjectiveEdgeNatIso lerayShriekTopReadNatIso)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem edge_abstract {D₁ D₂ C₀ M C 𝒜 : Type*} [Category* D₁] [Category* D₂] [Category* C₀]
    [Category* M] [Category* C] [Category* 𝒜] (E₁ : D₁ ⥤ C₀) (E₂ : D₂ ⥤ C₀)
    (Aj : C₀ ⥤ C) (A : C₀ ⥤ M) (B : M ⥤ C) (HS : C ⥤ 𝒜) (T : M ⥤ 𝒜)
    (c₁ : E₁ ⋙ Aj ≅ E₁ ⋙ A ⋙ B) (c₂ : E₂ ⋙ Aj ≅ E₂ ⋙ A ⋙ B)
    (tr₁ : (E₁ ⋙ A) ⋙ B ⋙ HS ≅ (E₁ ⋙ A) ⋙ T) (tr₂ : (E₂ ⋙ A) ⋙ B ⋙ HS ≅ (E₂ ⋙ A) ⋙ T)
    (ed₁ : E₁ ⋙ Aj ⋙ HS ≅ E₁ ⋙ A ⋙ T) (ed₂ : E₂ ⋙ Aj ⋙ HS ≅ E₂ ⋙ A ⋙ T)
    (hed₁ : ed₁ = ((Functor.associator E₁ Aj HS).symm ≪≫ Functor.isoWhiskerRight c₁ HS ≪≫
      Functor.isoWhiskerRight (Functor.associator E₁ A B).symm HS ≪≫ Functor.associator (E₁ ⋙ A) B HS ≪≫ tr₁ :
        E₁ ⋙ Aj ⋙ HS ≅ E₁ ⋙ A ⋙ T))
    (hed₂ : ed₂ = ((Functor.associator E₂ Aj HS).symm ≪≫ Functor.isoWhiskerRight c₂ HS ≪≫
      Functor.isoWhiskerRight (Functor.associator E₂ A B).symm HS ≪≫ Functor.associator (E₂ ⋙ A) B HS ≪≫ tr₂ :
        E₂ ⋙ Aj ⋙ HS ≅ E₂ ⋙ A ⋙ T))
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂)
    (hc : c₁.hom.app x₁ ≫ (A ⋙ B).map f = Aj.map f ≫ c₂.hom.app x₂)
    (htr : tr₁.hom.app x₁ ≫ T.map (A.map f) = HS.map (B.map (A.map f)) ≫ tr₂.hom.app x₂) :
    ed₁.hom.app x₁ ≫ (A ⋙ T).map f = (Aj ⋙ HS).map f ≫ ed₂.hom.app x₂ := by
  subst hed₁ hed₂
  have hc' : HS.map (c₁.hom.app x₁) ≫ HS.map (B.map (A.map f)) =
      HS.map (Aj.map f) ≫ HS.map (c₂.hom.app x₂) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg HS.map hc
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.comp_map,
    Category.assoc]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, htr,
    reassoc_of% hc', Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

private theorem topRead_nat_abstract {C₁ C₂ 𝒜 ℬ : Type*} [Category* C₁] [Category* C₂] [Category* 𝒜]
    [Category* ℬ] (Pf : C₁ ⥤ C₂) (H H0 : C₂ ⥤ ℬ) (Se S0 : 𝒜 ⥤ C₁)
    (shift : Se ⋙ Pf ⋙ H ≅ S0 ⋙ Pf ⋙ H0)
    {Y₁ Y₂ : C₁} {M₁ M₂ N₁ N₂ : 𝒜} (κ₁ : Y₁ ⟶ Se.obj M₁) (κ₂ : Y₂ ⟶ Se.obj M₂) (c₁ : M₁ ⟶ N₁)
    (c₂ : M₂ ⟶ N₂) (f : Y₁ ⟶ Y₂) (m : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    (hk : κ₁ ≫ Se.map m = f ≫ κ₂) (hc : m ≫ c₂ = c₁ ≫ g) :
    (H.map (Pf.map (κ₁ ≫ Se.map c₁)) ≫ shift.hom.app N₁) ≫ H0.map (Pf.map (S0.map g)) =
      H.map (Pf.map f) ≫ H.map (Pf.map (κ₂ ≫ Se.map c₂)) ≫ shift.hom.app N₂ := by
  have hs := shift.hom.naturality g
  simp only [Functor.comp_map] at hs
  have key : (κ₁ ≫ Se.map c₁) ≫ Se.map g = f ≫ κ₂ ≫ Se.map c₂ := by
    rw [Category.assoc, ← Se.map_comp, ← hc, Se.map_comp, reassoc_of% hk]
  rw [Category.assoc, ← hs, ← Category.assoc, ← H.map_comp, ← Pf.map_comp, key, Pf.map_comp, H.map_comp,
    Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayShriekTopReadNatIso_crossNat {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D D' : Type*} [Category* D] [Category* D']
    (F₁ : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (F₂ : D' ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℕ)
    [∀ x, (F₁.obj x).IsLE (e : ℤ)] [∀ x, ((F₁ ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    [∀ x, (F₂.obj x).IsLE (e : ℤ)] [∀ x, ((F₂ ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    (h₁ : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (F₁.obj x)) = 0)
    (h₂ : ∀ (x : D') (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (F₂.obj x)) = 0)
    (x : D) (x' : D') (f : F₁.obj x ⟶ F₂.obj x') :
    (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ F₁ e h₁).hom.app x ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map ((derivedPush p).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map ((shriek j).map
            ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).map f)))) =
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb j p).map f) ≫
        (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ F₂ e h₂).hom.app x' := by
  have hL : (lerayShriekAb j p).map f = (derivedPush p).map ((pullPlus (shriek j)).map f) := rfl
  rw [lerayShriekTopReadNatIso_hom_app, lerayShriekTopReadNatIso_hom_app, hL]
  exact topRead_nat_abstract (derivedPush p) _ _ _ _ (topReadShiftIso (smallEtalePushforward p) e d) _ _ _ _
    ((pullPlus (shriek j)).map f) _ _
    (topKappa_naturality (F₁ ⋙ pullPlus (shriek j)) (F₂ ⋙ pullPlus (shriek j)) (e : ℤ) x x'
      ((pullPlus (shriek j)).map f))
    ((exactPlusHomologyNatIso (shriek j) (e : ℤ)).hom.naturality f)

set_option backward.isDefEq.respectTransparency.types false in

/-- Cross naturality of the top-degree Leray edge isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (E₁ : D₁ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₁ : LerayLevelDiagram E₁)
    (E₂ : D₂ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₂ : LerayLevelDiagram E₂)
    [hB₁ : ∀ x, ((lerayShriekAb i r).obj (E₁.obj x)).IsLE (e : ℤ)]
    [hB₂ : ∀ x, ((lerayShriekAb i r).obj (E₂.obj x)).IsLE (e : ℤ)]
    (ht₁ : ∀ (x : D₁) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
        ((lerayShriekAb i r).obj (E₁.obj x))) = 0)
    (ht₂ : ∀ (x : D₂) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
        ((lerayShriekAb i r).obj (E₂.obj x))) = 0)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂) :
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hℓ E₁ hE₁ ht₁).hom.app x₁ ≫
        (lerayShriekAb i r ⋙ DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (e : ℤ) ⋙
          shriek k ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map f =
      (lerayShriekAb j p ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ))).map f ≫
        (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hℓ E₂ hE₂ ht₂).hom.app x₂ := by
  have : ∀ x, ((E₁ ⋙ lerayShriekAb i r).obj x).IsLE (e : ℤ) := hB₁
  have : ∀ x, ((E₂ ⋙ lerayShriekAb i r).obj x).IsLE (e : ℤ) := hB₂
  have : ∀ x, (((E₁ ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsLE (e : ℤ) :=
    fun x => pullPlus_isLE (shriek k) _ (e : ℤ)
  have : ∀ x, (((E₂ ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsLE (e : ℤ) :=
    fun x => pullPlus_isLE (shriek k) _ (e : ℤ)
  have hc := lerayProjectiveCompositionNatIso_crossNat w j p k q i r hp hq hr h E₁ hE₁ E₂ hE₂ f
  have htr := lerayShriekTopReadNatIso_crossNat k q hq d ℓ hd hℓ (E₁ ⋙ lerayShriekAb i r)
    (E₂ ⋙ lerayShriekAb i r) e ht₁ ht₂ x₁ x₂ ((lerayShriekAb i r).map f)
  exact edge_abstract E₁ E₂ (lerayShriekAb j p) (lerayShriekAb i r) (lerayShriekAb k q)
    (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ)))
    (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (e : ℤ) ⋙ shriek k ⋙
      DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙
      DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E₁ hE₁)
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E₂ hE₂)
    (lerayShriekTopReadNatIso k q hq d ℓ hd hℓ (E₁ ⋙ lerayShriekAb i r) e ht₁)
    (lerayShriekTopReadNatIso k q hq d ℓ hd hℓ (E₂ ⋙ lerayShriekAb i r) e ht₂)
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hℓ E₁ hE₁ ht₁)
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hℓ E₂ hE₂ ht₂) rfl rfl f hc htr

end WeilConjectures.Etale
end

end
