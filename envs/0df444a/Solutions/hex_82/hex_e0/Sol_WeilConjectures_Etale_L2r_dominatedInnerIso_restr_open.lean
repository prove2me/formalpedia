-- Prove2me | solution 1 for WeilConjectures.Etale.L2r.dominatedInnerIso_restr_open
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:51.026752+00:00
-- url     : https://prove2.me/submissions/cc6969ab-8075-4008-951c-0672a12aa3e3

import Mathlib
import Definitions.hex_6a.hex_62.Def_WeilConjectures_Etale_L2r_DominatedInnerIsoRestrOpenDefs
import Theorems.hex_14.hex_5e.Thm_WeilConjectures_Etale_L2ru1_restrCompPlusIso_eq_pullPlusRestrComp
import Theorems.hex_93.hex_4a.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_hom_eq
import Theorems.hex_bf.hex_53.Thm_WeilConjectures_Etale_dominatedInnerIso_restr
import Theorems.hex_62.hex_73.Thm_WeilConjectures_Etale_openShriekUnit_comp
import Theorems.hex_e0.hex_fb.Thm_WeilConjectures_Etale_pullPlusShriekComp_id_left
import Theorems.hex_f2.hex_89.Thm_WeilConjectures_Etale_restrBaseChange_hcomp_app
import Theorems.hex_a1.hex_2a.Thm_WeilConjectures_Homological_eq_of_map_eq_of_isIso_unit

attribute [local instance] WeilConjectures.Etale.L2r.l2rShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L2r.dominatedInnerIso_restr_open`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram openShriekUnitNatIso derivedPushOpenBaseChangeNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale.L2r

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

private lemma lOR_hom_app {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (lOR jP r g jV H j).hom.app K =
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (derivedPush r).map ((pullPlus (restr jP)).map ((pPSC j jP).hom.app K) ≫
          (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj K)) := by
  simp [WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict]
  rfl

/-- Restriction to an open subset of the inner dominated comparison -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T P T' P' : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P) [IsOpenImmersion t]
    (ρ : P' ⟶ P) [IsProper ρ] (hρ : LocallyProjective K ρ)
    (ρT : T' ⟶ T) [IsProper ρT] (hρT : LocallyProjective K ρT)
    (t' : T' ⟶ P') [IsOpenImmersion t'] (v' : X ⟶ T') [IsOpenImmersion v']
    (Ht : IsPullback t' ρT ρ t) (Hv : IsPullback v' (𝟙 X) ρT v)
    (H : IsPullback (v' ≫ t') (𝟙 X) ρ (v ≫ t))
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (x : D) :
    (pullPlus (restr t)).map ((dominatedInnerIso (v ≫ t) ρ hρ (v' ≫ t') H E hE).hom.app x) ≫
        (pullPlus (restr t)).map ((pPSC v t).hom.app (E.obj x)) ≫
        (openShriekUnitNatIso t).inv.app ((pullPlus (shriek v)).obj (E.obj x)) =
      (lOR t' ρT ρ t Ht v').hom.app (E.obj x) ≫
        (dominatedInnerIso v ρT hρT v' Hv E hE).hom.app x := by
  haveI : IsIso (oSA v).unit := inferInstanceAs (IsIso (openShriekUnitNatIso v).hom)
  refine WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit (oSA v)
    ((lOR t' ρT ρ t Ht v').app (E.obj x) ≪≫ (dominatedInnerIso v ρT hρT v' Hv E hE).app x)
    (Iso.refl _) ?_

  have e1 : ∀ {A B : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)} (f : A ⟶ B),
      (pullPlus (restr v)).map ((pullPlus (restr t)).map f) =
        (pullPlusRestrComp v t).inv.app A ≫ (pullPlus (restr (v ≫ t))).map f ≫
          (pullPlusRestrComp v t).hom.app B := by
    intro A B f
    erw [(pullPlusRestrComp v t).hom.naturality f, Iso.inv_hom_id_app_assoc]
    rfl
  have hb := dominatedInnerIso_restr (v ≫ t) ρ hρ (v' ≫ t') H E hE x
  have hb' := dominatedInnerIso_restr v ρT hρT v' Hv E hE x
  have hu := openShriekUnit_comp v t (E.obj x)
  have hu' : (oSA (v ≫ t)).unit.app (E.obj x) ≫
      (pullPlus (restr (v ≫ t))).map ((pPSC v t).hom.app (E.obj x)) ≫
        (pullPlusRestrComp v t).hom.app _ ≫
        (pullPlus (restr v)).map ((openShriekUnitNatIso t).inv.app ((pullPlus (shriek v)).obj (E.obj x))) =
      (oSA v).unit.app (E.obj x) := by
    rw [reassoc_of% hu]
    erw [Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp]
    erw [(openShriekUnitNatIso t).hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  simp only [Functor.map_comp, e1, Category.assoc]
  rw [hb, hb']
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_app_assoc, hu']
  simp only [← Category.assoc]
  rw [cancel_mono, cancel_mono]
  simp only [Category.assoc, lOR_hom_app, Functor.map_comp]
  have e₀ : (pullPlus (shriek (v' ≫ t'))).obj (E.obj x) =
      (pullPlus (shriek (𝟙 X ≫ v' ≫ t'))).obj (E.obj x) := by simp only [Category.id_comp]
  have e₀' : (pullPlus (shriek v')).obj (E.obj x) =
      (pullPlus (shriek (𝟙 X ≫ v'))).obj (E.obj x) := by simp only [Category.id_comp]
  have q1 : ∀ h : (lerayShriekAb (v' ≫ t') ρ).obj (E.obj x) =
      (lerayShriekAb (𝟙 X ≫ v' ≫ t') ρ).obj (E.obj x), eqToHom h = (derivedPush ρ).map (eqToHom e₀) :=
    fun h ↦ by rw [eqToHom_map]
  have q2 : ∀ h : (lerayShriekAb v' ρT).obj (E.obj x) =
      (lerayShriekAb (𝟙 X ≫ v') ρT).obj (E.obj x), eqToHom h = (derivedPush ρT).map (eqToHom e₀') :=
    fun h ↦ by rw [eqToHom_map]
  erw [q1, q2]
  have n1 := (derivedPushOpenBaseChangeNatIso (v' ≫ t') (𝟙 X) ρ (v ≫ t) H).hom.naturality (eqToHom e₀)
  have n2 := (derivedPushOpenBaseChangeNatIso v' (𝟙 X) ρT v Hv).hom.naturality
    ((pullPlus (restr t')).map ((pPSC v' t').hom.app (E.obj x)) ≫
      (openShriekUnitNatIso t').inv.app ((pullPlus (shriek v')).obj (E.obj x)) ≫ eqToHom e₀')
  simp only [Functor.comp_map, Functor.map_comp] at n1 n2
  erw [reassoc_of% n1]
  erw [reassoc_of% n2]
  have hh := restrBaseChange_hcomp_app Ht.w Hv.w H.w ((pullPlus (shriek (v' ≫ t'))).obj (E.obj x))
  rw [L2ru1.restrCompPlusIso_eq_pullPlusRestrComp, L2ru1.restrCompPlusIso_eq_pullPlusRestrComp,
    ← derivedPushOpenBaseChangeNatIso_hom_eq (v' ≫ t') (𝟙 X) ρ (v ≫ t) H,
    ← derivedPushOpenBaseChangeNatIso_hom_eq t' ρT ρ t Ht,
    ← derivedPushOpenBaseChangeNatIso_hom_eq v' (𝟙 X) ρT v Hv] at hh
  simp only [Iso.symm_hom] at hh
  erw [reassoc_of% hh]
  congr 2
  have k1 : (openShriekUnitNatIso (v' ≫ t')).inv.app
      ((𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf X))).obj (E.obj x)) =
      (pullPlus (restr (v' ≫ t'))).map ((pPSC v' t').hom.app (E.obj x)) ≫
        (pullPlusRestrComp v' t').hom.app _ ≫
        (pullPlus (restr v')).map ((openShriekUnitNatIso t').inv.app ((pullPlus (shriek v')).obj (E.obj x))) ≫
        (openShriekUnitNatIso v').inv.app ((𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf X))).obj (E.obj x)) := by
    have hu2 := openShriekUnit_comp v' t' (E.obj x)
    rw [← cancel_epi ((openShriekUnitNatIso (v' ≫ t')).hom.app (E.obj x))]
    erw [Iso.hom_inv_id_app, reassoc_of% hu2, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
      (openShriekUnitNatIso t').hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      (openShriekUnitNatIso v').hom_inv_id_app]
  have m1 := (openShriekUnitNatIso (v' ≫ t')).inv.naturality ((shriekIdPlus X).inv.app (E.obj x))
  have m2 := (openShriekUnitNatIso v').inv.naturality ((shriekIdPlus X).inv.app (E.obj x))
  have n3 := (pullPlusRestrComp v' t').inv.naturality ((pPSC v' t').hom.app (E.obj x))
  simp only [Functor.comp_map, Functor.id_map] at m1 m2 n3
  have core : (pullPlusRestrComp v' t').inv.app ((pullPlus (shriek (v' ≫ t'))).obj (E.obj x)) ≫
      (pullPlus (restr (v' ≫ t'))).map (eqToHom e₀) ≫
      (pullPlus (restr (v' ≫ t'))).map ((pPSC (𝟙 X) (v' ≫ t')).hom.app (E.obj x)) ≫
      (openShriekUnitNatIso (v' ≫ t')).inv.app ((pullPlus (shriek (𝟙 X))).obj (E.obj x)) =
    (pullPlus (restr v')).map ((pullPlus (restr t')).map ((pPSC v' t').hom.app (E.obj x))) ≫
      (pullPlus (restr v')).map ((openShriekUnitNatIso t').inv.app ((pullPlus (shriek v')).obj (E.obj x))) ≫
      (pullPlus (restr v')).map (eqToHom e₀') ≫
      (pullPlus (restr v')).map ((pPSC (𝟙 X) v').hom.app (E.obj x)) ≫
      (openShriekUnitNatIso v').inv.app ((pullPlus (shriek (𝟙 X))).obj (E.obj x)) := by
    rw [← Functor.map_comp_assoc (pullPlus (restr (v' ≫ t'))) (eqToHom e₀)]
    rw [pullPlusShriekComp_id_left (v' ≫ t') (E.obj x), m1]
    rw [← Functor.map_comp_assoc (pullPlus (restr v')) (eqToHom e₀'),
      pullPlusShriekComp_id_left v' (E.obj x), m2]
    rw [k1]
    simp only [Category.assoc]
    rw [← reassoc_of% n3]
    erw [Iso.inv_hom_id_app_assoc]
  have := congrArg (fun f ↦ (derivedPush (𝟙 X)).map f) core
  simpa only [Functor.map_comp] using this

end WeilConjectures.Etale.L2r
end

end
