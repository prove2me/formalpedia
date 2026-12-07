-- Prove2me | solution 1 for WeilConjectures.Etale.openProperExchange_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:02.400259+00:00
-- url     : https://prove2.me/submissions/db6e5a31-528d-48a4-9037-91d2dc922a66

import Mathlib
import Definitions.hex_1b.hex_00.Def_WeilConjectures_Etale_OpenProperExchangeBaseChangeDefs
import Theorems.hex_8c.hex_f4.Thm_WeilConjectures_Etale_derivedBaseChange_restr_cube
import Theorems.hex_27.hex_da.Thm_WeilConjectures_Etale_restrBaseChangePlus_shriekComp
import Theorems.hex_10.hex_ca.Thm_WeilConjectures_Etale_shriekBaseChangePlus_counit

attribute [local instance] WeilConjectures.Etale.o3bc5fShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openProperExchange_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb derivedPushOpenBaseChangeNatIso openShriekUnitNatIso)
open WeilConjectures.Etale.OpenProperExchange (openProperExchange openProperRestrictIso adjunctionExchange)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

private theorem assemble_abs {𝒴 𝒱 : Type*} [Category* 𝒴] [Category* 𝒱] (S : 𝒱 ⥤ 𝒴)
    {A₀ A₁ A₂ A₃ A₄ : 𝒴} {B₀ B₁ B₂ B₃ B₄ : 𝒱}
    (D0 : A₀ ⟶ A₂) (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (t₁ : A₂ ⟶ A₄) (t₂ : A₄ ⟶ A₃)
    (σ₀ : A₀ ⟶ S.obj B₀) (σ₁ : A₁ ⟶ S.obj B₁) (x : B₀ ⟶ B₁) (k : B₁ ⟶ B₂) (ε' : S.obj B₂ ⟶ A₂)
    (u : B₂ ⟶ B₃) (ε'' : S.obj B₃ ⟶ A₃) (y : B₀ ⟶ B₄) (z : B₄ ⟶ B₃) (D1 : S.obj B₄ ⟶ A₃)
    (hd : D0 = a ≫ b) (hd' : D1 = S.map z ≫ ε'') (hc : b = σ₁ ≫ S.map k ≫ ε')
    (n3 : a ≫ σ₁ = σ₀ ≫ S.map x) (n4 : S.map u ≫ ε'' = ε' ≫ t₁ ≫ t₂)
    (core : x ≫ k ≫ u = y ≫ z) :
    D0 ≫ t₁ ≫ t₂ = σ₀ ≫ S.map y ≫ D1 := by
  have hS := congrArg S.map core
  simp only [Functor.map_comp] at hS
  rw [hd, hd', hc]
  simp only [Category.assoc]
  rw [reassoc_of% n3, ← n4, reassoc_of% hS]

section Lecture

variable {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j]

private lemma openProperExchange_app (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (openProperExchange jP r g jV H j (𝟭 _)).app K =
      (pullPlus (shriek jV)).map ((openProperRestrictIso jP r g jV H j).inv.app K) ≫
        (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction jV).counit.app
          ((lerayShriekAb (j ≫ jP) g).obj K) := by
  simp [openProperExchange, adjunctionExchange]

private lemma openProperRestrictIso_hom_app (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (openProperRestrictIso jP r g jV H j).hom.app K =
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (derivedPush r).map ((pullPlus (restr jP)).map
            ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K) ≫
          (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj K)) := by
  simp [openProperRestrictIso, WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict]
  rfl

end Lecture

variable {U P X V Y U' P' X' V' Y' : Scheme.{0}}
  {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X} [IsOpenImmersion jP] {r : P ⟶ V} {g : X ⟶ Y}
  {jV : V ⟶ Y} [IsOpenImmersion jV]
  {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP'] {r' : P' ⟶ V'}
  {g' : X' ⟶ Y'} {jV' : V' ⟶ Y'} [IsOpenImmersion jV']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}

/-- The open–proper exchange commutes with base change -/
theorem _root_.solution (H : IsPullback jP r g jV) (H' : IsPullback jP' r' g' jV')
    (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX) (hV : IsPullback vV jV' jV v)
    (wG : vX ≫ g = g' ≫ v) (wR : vP ≫ r = r' ≫ vV)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (pullPlus (smallEtalePullback v)).map ((openProperExchange jP r g jV H j (𝟭 _)).app K) ≫
        (derivedBaseChange wG).app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (derivedPush g').map ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K) =
      (shriekBaseChangePlus hV).hom.app ((lerayShriekAb j r).obj K) ≫
        (pullPlus (shriek jV')).map ((derivedBaseChange wR).app ((pullPlus (shriek j)).obj K) ≫
          (derivedPush r').map ((shriekBaseChangePlus hj).hom.app K)) ≫
        (openProperExchange jP' r' g' jV' H' j' (𝟭 _)).app
          ((pullPlus (smallEtalePullback vU)).obj K) := by

  have core : (restrBaseChangePlus hV).hom.app ((lerayShriekAb (j ≫ jP) g).obj K) ≫
      (pullPlus (restr jV')).map ((derivedBaseChange wG).app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (derivedPush g').map ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K)) ≫
      (openProperRestrictIso jP' r' g' jV' H' j').hom.app ((pullPlus (smallEtalePullback vU)).obj K) =
    (pullPlus (smallEtalePullback vV)).map ((openProperRestrictIso jP r g jV H j).hom.app K) ≫
      (derivedBaseChange wR).app ((pullPlus (shriek j)).obj K) ≫
      (derivedPush r').map ((shriekBaseChangePlus hj).hom.app K) := by
    rw [openProperRestrictIso_hom_app, openProperRestrictIso_hom_app]
    have n1 := (derivedPushOpenBaseChangeNatIso jP' r' g' jV' H').hom.naturality
      ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K)
    have hA := derivedBaseChange_restr_cube H H' hV hP wG wR ((pullPlus (shriek (j ≫ jP))).obj K)
    have hB := congrArg (fun t ↦ (derivedPush r').map t) (restrBaseChangePlus_shriekComp hj hP K)
    have n2 := (derivedBaseChange wR).naturality
      ((pullPlus (restr jP)).map
          ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K) ≫
        (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj K))
    dsimp only [derivedPull] at hA
    simp only [Functor.map_comp, Category.assoc, Functor.comp_map] at n1 n2 hA hB ⊢
    erw [reassoc_of% n1, reassoc_of% hA, hB, reassoc_of% n2]

  have core' : (pullPlus (smallEtalePullback vV)).map
        ((openProperRestrictIso jP r g jV H j).inv.app K) ≫
      (restrBaseChangePlus hV).hom.app ((lerayShriekAb (j ≫ jP) g).obj K) ≫
      (pullPlus (restr jV')).map ((derivedBaseChange wG).app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (derivedPush g').map ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K)) =
    ((derivedBaseChange wR).app ((pullPlus (shriek j)).obj K) ≫
      (derivedPush r').map ((shriekBaseChangePlus hj).hom.app K)) ≫
      (openProperRestrictIso jP' r' g' jV' H' j').inv.app ((pullPlus (smallEtalePullback vU)).obj K) := by
    rw [← cancel_epi ((pullPlus (smallEtalePullback vV)).map
      ((openProperRestrictIso jP r g jV H j).hom.app K)), ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← cancel_mono ((openProperRestrictIso jP' r' g' jV' H' j').hom.app
        ((pullPlus (smallEtalePullback vU)).obj K))]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id, core]
  have n3 := (shriekBaseChangePlus hV).hom.naturality
    ((openProperRestrictIso jP r g jV H j).inv.app K)
  have n4 := (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction jV').counit.naturality
    ((derivedBaseChange wG).app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
      (derivedPush g').map ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K))
  have hc := shriekBaseChangePlus_counit hV ((lerayShriekAb (j ≫ jP) g).obj K)
  simp only [Functor.comp_map] at n3 n4
  exact assemble_abs (pullPlus (shriek jV')) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((congrArg (fun t ↦ (pullPlus (smallEtalePullback v)).map t)
      (openProperExchange_app jP r g jV H j K)).trans (Functor.map_comp _ _ _))
    (openProperExchange_app jP' r' g' jV' H' j' ((pullPlus (smallEtalePullback vU)).obj K))
    hc n3 n4 core'

end WeilConjectures.Etale
end

end
