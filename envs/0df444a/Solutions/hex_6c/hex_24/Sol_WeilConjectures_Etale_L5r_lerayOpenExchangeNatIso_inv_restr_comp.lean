-- Prove2me | solution 1 for WeilConjectures.Etale.L5r.lerayOpenExchangeNatIso_inv_restr_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:42.407004+00:00
-- url     : https://prove2.me/submissions/a594e1ff-85b9-482c-84e4-6f1825a0b989

import Mathlib
import Definitions.hex_9d.hex_73.Def_WeilConjectures_Etale_L5r_LerayOpenExchangeNatIsoInvRestrCompDefs
import Theorems.hex_14.hex_5e.Thm_WeilConjectures_Etale_L2ru1_restrCompPlusIso_eq_pullPlusRestrComp
import Theorems.hex_93.hex_4a.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_hom_eq
import Theorems.hex_77.hex_70.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_inv_restr
import Theorems.hex_62.hex_73.Thm_WeilConjectures_Etale_openShriekUnit_comp
import Theorems.hex_3f.hex_b8.Thm_WeilConjectures_Etale_pullPlusShriekComp_assoc
import Theorems.hex_f2.hex_89.Thm_WeilConjectures_Etale_restrBaseChange_hcomp_app
import Theorems.hex_a1.hex_2a.Thm_WeilConjectures_Homological_eq_of_map_eq_of_isIso_unit

attribute [local instance] WeilConjectures.Etale.L5r.l5rShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L5r.lerayOpenExchangeNatIso_inv_restr_comp`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram openShriekUnitNatIso derivedPushOpenBaseChangeNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale.L5r

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

private lemma lOR_hom_app {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (lOR jP r g jV H j).hom.app L =
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app ((pullPlus (shriek (j ≫ jP))).obj L) ≫
        (derivedPush r).map ((pullPlus (restr jP)).map ((pPSC j jP).hom.app L) ≫
          (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj L)) := by
  simp [WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict]
  rfl

private lemma unitInv_comp {X T P : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P)
    [IsOpenImmersion t] (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (openShriekUnitNatIso (v ≫ t)).inv.app M =
      (pullPlus (restr (v ≫ t))).map ((pPSC v t).hom.app M) ≫
        (pullPlusRestrComp v t).hom.app _ ≫
        (pullPlus (restr v)).map ((openShriekUnitNatIso t).inv.app ((pullPlus (shriek v)).obj M)) ≫
        (openShriekUnitNatIso v).inv.app M := by
  have hu2 := openShriekUnit_comp v t M
  rw [← cancel_epi ((openShriekUnitNatIso (v ≫ t)).hom.app M)]
  erw [Iso.hom_inv_id_app, reassoc_of% hu2, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    (openShriekUnitNatIso t).hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    (openShriekUnitNatIso v).hom_inv_id_app]

private lemma core {X A₁ A₁₂ T₁ : Scheme.{0}} (v₁ : X ⟶ A₁) [IsOpenImmersion v₁] (τ : A₁ ⟶ A₁₂)
    [IsOpenImmersion τ] (t₁₂ : A₁₂ ⟶ T₁) [IsOpenImmersion t₁₂]
    (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (e₀ : (pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj L = (pullPlus (shriek ((v₁ ≫ τ) ≫ t₁₂))).obj L) :
    (pullPlusRestrComp τ t₁₂).inv.app ((pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj L) ≫
        (pullPlus (restr (τ ≫ t₁₂))).map ((pPSC v₁ (τ ≫ t₁₂)).hom.app L) ≫
        (openShriekUnitNatIso (τ ≫ t₁₂)).inv.app ((pullPlus (shriek v₁)).obj L) =
      (pullPlus (restr τ)).map ((pullPlus (restr t₁₂)).map (eqToHom e₀)) ≫
        (pullPlus (restr τ)).map ((pullPlus (restr t₁₂)).map ((pPSC (v₁ ≫ τ) t₁₂).hom.app L)) ≫
        (pullPlus (restr τ)).map ((openShriekUnitNatIso t₁₂).inv.app ((pullPlus (shriek (v₁ ≫ τ))).obj L)) ≫
        (pullPlus (restr τ)).map ((pPSC v₁ τ).hom.app L) ≫
        (openShriekUnitNatIso τ).inv.app ((pullPlus (shriek v₁)).obj L) := by
  rw [unitInv_comp τ t₁₂]
  have hf := pullPlusShriekComp_assoc v₁ τ t₁₂ L
  have hf' : (pullPlus (restr (τ ≫ t₁₂))).map ((pPSC v₁ (τ ≫ t₁₂)).hom.app L) ≫
      (pullPlus (restr (τ ≫ t₁₂))).map ((pPSC τ t₁₂).hom.app ((pullPlus (shriek v₁)).obj L)) =
      (pullPlus (restr (τ ≫ t₁₂))).map (eqToHom e₀ ≫ (pPSC (v₁ ≫ τ) t₁₂).hom.app L ≫
        (pullPlus (shriek t₁₂)).map ((pPSC v₁ τ).hom.app L)) := by
    rw [← Functor.map_comp, hf]
  rw [reassoc_of% hf']
  have n3 := (pullPlusRestrComp τ t₁₂).inv.naturality (eqToHom e₀ ≫ (pPSC (v₁ ≫ τ) t₁₂).hom.app L ≫
        (pullPlus (shriek t₁₂)).map ((pPSC v₁ τ).hom.app L))
  simp only [Functor.comp_map] at n3
  rw [← reassoc_of% n3]
  erw [Iso.inv_hom_id_app_assoc]
  have m := (openShriekUnitNatIso t₁₂).inv.naturality ((pPSC v₁ τ).hom.app L)
  simp only [Functor.comp_map, Functor.id_map] at m
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (pullPlus (restr τ)) ((pullPlus (restr t₁₂)).map
    ((pullPlus (shriek t₁₂)).map ((pPSC v₁ τ).hom.app L)))]
  erw [m]
  rw [Functor.map_comp_assoc]

private lemma lOR_hcomp {X A₁ A₁₂ T₁ Y₁ A₂ T₂ : Scheme.{0}} (v₁ : X ⟶ A₁) [IsOpenImmersion v₁]
    (τ : A₁ ⟶ A₁₂) [IsOpenImmersion τ] (t₁₂ : A₁₂ ⟶ T₁) [IsOpenImmersion t₁₂] (s₁ : A₁ ⟶ Y₁)
    (π : A₁₂ ⟶ A₂) (β : T₁ ⟶ T₂) (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] (t₂ : A₂ ⟶ T₂)
    [IsOpenImmersion t₂] (H₁₂ : IsPullback t₁₂ π β t₂) (Hτ : IsPullback τ s₁ π v₂)
    (Hc : IsPullback (τ ≫ t₁₂) s₁ β (v₂ ≫ t₂)) (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (e₀ : (pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj L = (pullPlus (shriek ((v₁ ≫ τ) ≫ t₁₂))).obj L) :
    (pullPlusRestrComp v₂ t₂).inv.app ((derivedPush β).obj ((pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj L)) ≫
        (lOR (τ ≫ t₁₂) s₁ β (v₂ ≫ t₂) Hc v₁).hom.app L =
      (pullPlus (restr v₂)).map ((pullPlus (restr t₂)).map ((derivedPush β).map (eqToHom e₀))) ≫
        (pullPlus (restr v₂)).map ((lOR t₁₂ π β t₂ H₁₂ (v₁ ≫ τ)).hom.app L) ≫
        (lOR τ s₁ π v₂ Hτ v₁).hom.app L := by
  rw [lOR_hom_app, lOR_hom_app, lOR_hom_app]
  have hh := restrBaseChange_hcomp_app H₁₂.w Hτ.w Hc.w ((pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj L)
  rw [L2ru1.restrCompPlusIso_eq_pullPlusRestrComp, L2ru1.restrCompPlusIso_eq_pullPlusRestrComp,
    ← derivedPushOpenBaseChangeNatIso_hom_eq (τ ≫ t₁₂) s₁ β (v₂ ≫ t₂) Hc,
    ← derivedPushOpenBaseChangeNatIso_hom_eq t₁₂ π β t₂ H₁₂,
    ← derivedPushOpenBaseChangeNatIso_hom_eq τ s₁ π v₂ Hτ] at hh
  simp only [Iso.symm_hom] at hh
  erw [reassoc_of% hh]
  have n1 := (derivedPushOpenBaseChangeNatIso t₁₂ π β t₂ H₁₂).hom.naturality (eqToHom e₀)
  have n2 := (derivedPushOpenBaseChangeNatIso τ s₁ π v₂ Hτ).hom.naturality
    ((pullPlus (restr t₁₂)).map (eqToHom e₀) ≫
      (pullPlus (restr t₁₂)).map ((pPSC (v₁ ≫ τ) t₁₂).hom.app L) ≫
      (openShriekUnitNatIso t₁₂).inv.app ((pullPlus (shriek (v₁ ≫ τ))).obj L))
  simp only [Functor.comp_map, Functor.map_comp] at n1 n2
  simp only [Functor.map_comp, Category.assoc] at n2 ⊢
  rw [← Functor.map_comp_assoc (pullPlus (restr v₂)) ((pullPlus (restr t₂)).map ((derivedPush β).map (eqToHom e₀)))]
  erw [n1]
  rw [Functor.map_comp_assoc]
  erw [reassoc_of% n2]
  congr 2
  have := congrArg (fun f ↦ (derivedPush s₁).map f) (core v₁ τ t₁₂ L e₀)
  simpa only [Functor.map_comp, Category.assoc] using this

/-- Restriction of the exchange isomorphism along an open subset of the base crossed by the lower open -/
theorem _root_.solution {𝕜 : Type} [Field 𝕜] [PerfectField 𝕜]
    {X A₁ A₁₂ T₁ Y₁ A₂ T₂ : Scheme.{0}} (v₁ : X ⟶ A₁) [IsOpenImmersion v₁]
    (τ : A₁ ⟶ A₁₂) [IsOpenImmersion τ] (t₁₂ : A₁₂ ⟶ T₁) [IsOpenImmersion t₁₂] (s₁ : A₁ ⟶ Y₁)
    (π : A₁₂ ⟶ A₂) [IsProper π] (hπ : LocallyProjective 𝕜 π) (β : T₁ ⟶ T₂) [IsProper β]
    (hβ : LocallyProjective 𝕜 β) (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] (t₂ : A₂ ⟶ T₂)
    [IsOpenImmersion t₂] (H₁₂ : IsPullback t₁₂ π β t₂) (Hτ : IsPullback τ s₁ π v₂)
    (Hc : IsPullback (τ ≫ t₁₂) s₁ β (v₂ ≫ t₂))
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (x : D) :
    (pullPlus (restr t₂)).map ((lerayOpenExchangeNatIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE).inv.app x) ≫
        (pullPlus (restr t₂)).map ((pPSC v₂ t₂).hom.app ((lerayShriekAb v₁ s₁).obj (E.obj x))) ≫
        (openShriekUnitNatIso t₂).inv.app ((pullPlus (shriek v₂)).obj ((lerayShriekAb v₁ s₁).obj (E.obj x))) =
      eqToHom (by rw [shriekAb_congr (Category.assoc v₁ τ t₁₂).symm β]; rfl) ≫
        (lOR t₁₂ π β t₂ H₁₂ (v₁ ≫ τ)).hom.app (E.obj x) ≫
        (lerayOpenExchangeNatIso τ s₁ π hπ v₂ Hτ v₁ E hE).inv.app x := by
  have : IsIso (oSA v₂).unit := inferInstanceAs (IsIso (openShriekUnitNatIso v₂).hom)
  refine WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit (oSA v₂)
    (A := (lerayShriekAb v₁ s₁).obj (E.obj x)) (B := (lerayShriekAb v₁ s₁).obj (E.obj x))
    ((pullPlus (restr t₂)).mapIso
      (((lerayOpenExchangeNatIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE).app x).symm ≪≫
        (pPSC v₂ t₂).app ((lerayShriekAb v₁ s₁).obj (E.obj x))) ≪≫
      (openShriekUnitNatIso t₂).symm.app ((pullPlus (shriek v₂)).obj ((lerayShriekAb v₁ s₁).obj (E.obj x))))
    (Iso.refl _) ?_
  have e1 : ∀ {A B : DerivedCategory.Plus (SmallEtaleAbelianSheaf T₂)} (f : A ⟶ B),
      (pullPlus (restr v₂)).map ((pullPlus (restr t₂)).map f) =
        (pullPlusRestrComp v₂ t₂).inv.app A ≫ (pullPlus (restr (v₂ ≫ t₂))).map f ≫
          (pullPlusRestrComp v₂ t₂).hom.app B := by
    intro A B f
    erw [(pullPlusRestrComp v₂ t₂).hom.naturality f, Iso.inv_hom_id_app_assoc]
    rfl
  have hu := openShriekUnit_comp v₂ t₂ ((lerayShriekAb v₁ s₁).obj (E.obj x))
  have hu' : (oSA (v₂ ≫ t₂)).unit.app ((lerayShriekAb v₁ s₁).obj (E.obj x)) ≫
      (pullPlus (restr (v₂ ≫ t₂))).map ((pPSC v₂ t₂).hom.app ((lerayShriekAb v₁ s₁).obj (E.obj x))) ≫
        (pullPlusRestrComp v₂ t₂).hom.app _ ≫
        (pullPlus (restr v₂)).map ((openShriekUnitNatIso t₂).inv.app
          ((pullPlus (shriek v₂)).obj ((lerayShriekAb v₁ s₁).obj (E.obj x)))) =
      (oSA v₂).unit.app ((lerayShriekAb v₁ s₁).obj (E.obj x)) := by
    erw [reassoc_of% hu]
    erw [Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp]
    erw [(openShriekUnitNatIso t₂).hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have kc := lerayOpenExchangeNatIso_inv_restr (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE x
  have kτ := lerayOpenExchangeNatIso_inv_restr τ s₁ π hπ v₂ Hτ v₁ E hE x
  simp only [Functor.map_comp, e1, Category.assoc]
  rw [kc, kτ]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_app_assoc, hu']
  simp only [← Category.assoc]
  rw [cancel_mono]
  have e₀ : (pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj (E.obj x) =
      (pullPlus (shriek ((v₁ ≫ τ) ≫ t₁₂))).obj (E.obj x) := by simp only [Category.assoc]
  have q : ∀ h : (pullPlus (restr t₂)).obj ((lerayShriekAb (v₁ ≫ τ ≫ t₁₂) β).obj (E.obj x)) =
      (pullPlus (restr t₂)).obj ((lerayShriekAb ((v₁ ≫ τ) ≫ t₁₂) β).obj (E.obj x)),
      eqToHom h = (pullPlus (restr t₂)).map ((derivedPush β).map (eqToHom e₀)) :=
    fun h ↦ by rw [eqToHom_map, eqToHom_map]
  erw [q]
  simp only [Category.assoc]
  exact lOR_hcomp v₁ τ t₁₂ s₁ π β v₂ t₂ H₁₂ Hτ Hc (E.obj x) e₀

end WeilConjectures.Etale.L5r
end

end
