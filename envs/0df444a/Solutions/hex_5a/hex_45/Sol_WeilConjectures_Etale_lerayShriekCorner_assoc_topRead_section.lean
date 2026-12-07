-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_assoc_topRead_section
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:33.609802+00:00
-- url     : https://prove2.me/submissions/d403e438-a897-4d3c-98b6-b8a7823d023f

import Mathlib
import Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels
import Theorems.hex_2a.hex_66.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_homology_single
import Theorems.hex_39.hex_ea.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_shriek
import Theorems.hex_75.hex_1d.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_single

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_assoc_topRead_section`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayShriekTopReadNatIso exactPlusSingleNatIso exactPlusHomologyNatIso shriekHigherNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance s1aShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriek_isLE {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℤ) [L.IsLE e] :
    ((pullPlus (shriek j)).obj L).IsLE e := by
  let M := (pullPlus (shriek j)).obj L
  apply (M.isLE_ι_obj_iff e).1
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact ((shriek j).map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L e i hi)).of_iso
    ((exactPlusHomologyNatIso (shriek j) i).app L)

private lemma tors_iso {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] {A B : 𝒞} (e : A ≅ B) {n : ℕ}
    (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

private lemma hZ_abs {𝒜 𝒴 : Type*} [Category* 𝒜] [Category* 𝒴] (Hf : ℤ → 𝒜 ⥤ 𝒴) {n₁ n₂ n₃ : ℤ}
    (h₁₂ : n₁ = n₂) (h₃₁ : n₃ = n₁) {Z W W' : 𝒜} (sw : Z ⟶ W) (si : W ⟶ W') (sh : W' ⟶ W) (bi : W ⟶ Z)
    (hsi : si ≫ sh = 𝟙 W) (hsw : sw ≫ bi = 𝟙 Z) (p : (Hf n₁).obj Z = (Hf n₂).obj Z)
    (p' : (Hf n₂).obj W' = (Hf n₃).obj W') (p'' : (Hf n₃).obj Z = (Hf n₁).obj Z)
    (TRa : (Hf n₂).obj Z ⟶ (Hf n₃).obj W') (hTR : TRa = (Hf n₂).map (sw ≫ si) ≫ eqToHom p') :
    (eqToHom p ≫ TRa ≫ (Hf n₃).map sh) ≫ (Hf n₃).map bi ≫ eqToHom p'' = 𝟙 _ := by
  subst hTR h₁₂ h₃₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp]
  rw [reassoc_of% hsi, hsw, CategoryTheory.Functor.map_id]

private lemma map_inv_hom {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) {A B : 𝒞} (α : A ≅ B) :
    F.map α.inv ≫ F.map α.hom = 𝟙 _ := by
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- The top reading of a degree-zero truncated Leray input is a section of the exchange isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T E S P M₁ Q₁ M₂ Q M₃ : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (i₁ : X ⟶ M₁) [IsOpenImmersion i₁] (r₁ : M₁ ⟶ T) [IsProper r₁]
    (k₁ : T ⟶ Q₁) [IsOpenImmersion k₁] (q₁ : Q₁ ⟶ S) [IsProper q₁]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] [PreservesFiniteLimits (shriek i₂)] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (k : E ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i₃ : X ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q₁ ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace T]
    [IsLocallyNoetherian S] [IsLocallyNoetherian E]
    (hp : LocallyProjective K p) (hr₁ : LocallyProjective K r₁) (hq₁ : LocallyProjective K q₁)
    (hr₂ : LocallyProjective K r₂) (hq : LocallyProjective K q) (hr₃ : LocallyProjective K r₃)
    (h₁ : j ≫ p = ((i₁ ≫ r₁) ≫ k₁) ≫ q₁) (h₂ : k₁ ≫ q₁ = ((i₂ ≫ r₂) ≫ k) ≫ q)
    (h₃ : j ≫ p = ((i₃ ≫ r₃) ≫ k) ≫ q) (h₄ : i₃ ≫ r₃ = ((i₁ ≫ r₁) ≫ i₂) ≫ r₂) (d e ℓ : ℕ)
    (hd₁ : ∀ s : S, topologicalKrullDim ↥((k₁ ≫ q₁).base ⁻¹' {s}) ≤ (d + e : ℕ))
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he₂ : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ e)
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hE : IsUnit (ℓ : Γ(E, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    (hG' : LerayLevelDiagram ((G ⋙ RfShriek.higher i₁ r₁ (2 * 0)) ⋙ Sp (SmallEtaleAbelianSheaf T) 0))
    [∀ x, ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE
      ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))).IsLE
      ((2 * e : ℕ) : ℤ)]
    (htT : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)) = 0)
    (ht₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * 0)) ⋙ Sp _ 0).obj x))) = 0)
    (ht₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x))) = 0)
    (ht₅ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))) = 0)
    [∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙
      Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)] (x : D) :
    (eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₂ r₂).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)))
          (by push_cast; ring : ((2 * e : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 2 * (e : ℤ))) ≫
        (lerayShriekTopReadNatIso i₂ r₂ hr₂ e ℓ he₂ hE (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) 0
          htT).hom.app x ≫
        (Hp _ (2 * (e : ℤ))).map ((derivedPush r₂).map ((Sp _ 0).map ((shriek i₂).map
          ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf T)).hom.app ((Hp _ ((0 : ℕ) : ℤ)).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x))))))) ≫
    (derivedPush r₂ ⋙ Hp (SmallEtaleAbelianSheaf E) (2 * (e : ℤ))).map
      ((exactPlusSingleNatIso (shriek i₂) 0).inv.app
        ((Hp (SmallEtaleAbelianSheaf T) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
    eqToHom (by rfl) = 𝟙 _ := by
  haveI iL : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)).IsLE _)
  haveI iL0 : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x).IsLE ((0 : ℕ) : ℤ) := iL
  haveI iLa : ∀ x, ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))).IsLE _)
  haveI iLa' : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂).obj x).IsLE ((2 * e : ℕ) : ℤ) := iLa
  haveI iE3 : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₃ r₃).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x)).IsLE _)
  haveI iK0 : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj
      ((Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x))).IsLE _)
  haveI iK0a : ∀ x, ((lerayShriekAb i₂ r₂).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦ by
    have h2x : ((lerayShriekAb i₂ r₂).obj ((Sp _ 0).obj ((RfShriek.higher i₁ r₁ (2 * 0)).obj (G.obj x)))).IsLE
        ((2 * e : ℕ) : ℤ) :=
      inferInstanceAs (((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE _)
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso ((lerayShriekAb i₂ r₂).mapIso
      ((Sp _ 0).mapIso ((shriekHigherNatIso i₁ r₁ (2 * 0)).app (G.obj x)))).symm _
  have hL := lerayLevelDiagram_comp_shriek i₁ r₁ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG
  have hL0 : LerayLevelDiagram (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) := lerayLevelDiagram_comp_homology_single ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) hL ((0 : ℕ) : ℤ)
  have t₃ := htT
  have t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x))) = 0 :=
    fun x a ↦ by
      obtain ⟨N, hN⟩ := ht₂ x a
      exact ⟨N, tors_iso ((Hp _ a).mapIso ((lerayShriekAb i₂ r₂).mapIso
        ((Sp _ 0).mapIso ((shriekHigherNatIso i₁ r₁ (2 * 0)).app (G.obj x))))) hN⟩
  haveI i0 : ∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj
    x).IsLE ((0 : ℕ) : ℤ) := iK0
  haveI : ∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ))
    ⋙ pullPlus (shriek i₂)).obj x).IsLE ((0 : ℕ) : ℤ) := fun x ↦ shriek_isLE i₂ _ _
  have ts := lerayShriekTopReadNatIso_single i₂ r₂ hr₂ e ℓ he₂ hE (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ))
    t₃ x
  refine hZ_abs (fun n ↦ derivedPush r₂ ⋙ Hp (SmallEtaleAbelianSheaf E) n) (n₁ := ((2 * e : ℕ) : ℤ))
    (n₂ := ((0 : ℕ) : ℤ) + 2 * (e : ℤ)) (n₃ := 2 * (e : ℤ)) (by push_cast; ring) (by push_cast; ring)
    _ _ _ _ ?_ ?_ _ _ _ _ ts
  · exact map_inv_hom (shriek i₂ ⋙ Sp (SmallEtaleAbelianSheaf M₂) ((0 : ℕ) : ℤ))
      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf T)).app ((Hp _ ((0 : ℕ) : ℤ)).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)))
  · exact Iso.hom_inv_id_app _ _

end WeilConjectures.Etale
end

end
