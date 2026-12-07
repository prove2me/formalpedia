-- Prove2me | solution 1 for WeilConjectures.Etale.dominatedInnerIso_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:29.171293+00:00
-- url     : https://prove2.me/submissions/be89baea-dedf-4ea8-bb4d-08228bbe5cd0

import Mathlib
import Theorems.hex_3d.hex_22.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_right
import Theorems.hex_ac.hex_e0.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_congr
import Theorems.hex_55.hex_28.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_vcomp_app
import Theorems.hex_db.hex_1a.Thm_WeilConjectures_Etale_dominatedInnerIso_restr_normal
import Theorems.hex_a1.hex_2a.Thm_WeilConjectures_Homological_eq_of_map_eq_of_isIso_unit

attribute [local instance] WeilConjectures.Etale.sq1ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dominatedInnerIso_comp`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram derivedPushCompositionNatIso derivedPushOpenBaseChangeNatIso openShriekUnitNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction

section Lectures

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P T S : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (a : T ⟶ P)
  [IsProper a]
  (u : X ⟶ T)
  [IsOpenImmersion u]
  {D : Type*}
  [Category* D]
  (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

end Lectures

private theorem chainInner {C : Type*} [Category* C]
    {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ Y₁₁ Y₁₂ : C}
    (Dm : Y₀ ⟶ Y₁) (Ry : Y₁ ⟶ Y₂) (B1 : Y₂ ⟶ Y₃) (p1 : Y₃ ⟶ Y₄) (o1 : Y₄ ⟶ Y₅) (η : Y₅ ⟶ Y₆)
    (B1' : Y₁ ⟶ Y₇) (R1y : Y₇ ⟶ Y₃) (p1' : Y₇ ⟶ Y₈) (y : Y₈ ⟶ Y₄)
    (B3 : Y₈ ⟶ Y₉) (p3 : Y₉ ⟶ Y₁₀) (o3 : Y₁₀ ⟶ Y₅) (R1B3 : Y₇ ⟶ Y₁₁) (p1'' : Y₁₁ ⟶ Y₉)
    (B' : Y₀ ⟶ Y₁₂) (dpc : Y₁₂ ⟶ Y₁₁) (e : Y₁₂ ⟶ Y₉) (B13 : Y₀ ⟶ Y₉)
    (n1 : Ry ≫ B1 = B1' ≫ R1y) (n2 : R1y ≫ p1 = p1' ≫ y) (n4 : y ≫ o1 = B3 ≫ p3 ≫ o3)
    (n3 : p1' ≫ B3 = R1B3 ≫ p1'') (c : Dm ≫ B1' ≫ R1B3 = B' ≫ dpc) (g : dpc ≫ p1'' = e)
    (t : B' ≫ e = B13) :
    B13 ≫ p3 ≫ o3 ≫ η = Dm ≫ Ry ≫ B1 ≫ p1 ≫ o1 ≫ η := by
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n4, reassoc_of% n3, reassoc_of% c, reassoc_of% g,
    reassoc_of% t]

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P S T₁ T₃ : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (a₁ : T₁ ⟶ P)
  [IsProper a₁]
  (ha₁ : LocallyProjective K a₁)
  (u₁ : X ⟶ T₁)
  [IsOpenImmersion u₁]
  (H₁ : IsPullback u₁ (𝟙 X) a₁ j)
  (r : T₃ ⟶ T₁)
  [IsProper r]
  (hr : LocallyProjective K r)
  (u₃ : X ⟶ T₃)
  [IsOpenImmersion u₃]
  (H₃ : IsPullback u₃ (𝟙 X) r u₁)
  [IsProper (r ≫ a₁)]
  (hra : LocallyProjective K (r ≫ a₁))
  (H₁₃ : IsPullback u₃ (𝟙 X) (r ≫ a₁) j)
  {D : Type*}
  [Category* D]
  (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

/-- The inner dominated comparison is transitive -/
theorem _root_.solution (x : D) :
    (dominatedInnerIso j (r ≫ a₁) hra u₃ H₁₃ E hE).hom.app x =
      (derivedPushCompositionNatIso r a₁).hom.app ((pullPlus (shriek u₃)).obj (E.obj x)) ≫
        (derivedPush a₁).map ((dominatedInnerIso u₁ r hr u₃ H₃ E hE).hom.app x) ≫
        (dominatedInnerIso j a₁ ha₁ u₁ H₁ E hE).hom.app x := by
  have : IsIso (oSA j).unit := by
    have h := (openShriekUnitNatIso j).isIso_hom
    exact h
  refine eq_of_map_eq_of_isIso_unit (oSA j)
    ((dominatedInnerIso j (r ≫ a₁) hra u₃ H₁₃ E hE).app x) (Iso.refl _) ?_
  let J₃ := (pullPlus (shriek u₃)).obj (E.obj x)
  let y := (dominatedInnerIso u₁ r hr u₃ H₃ E hE).hom.app x
  have Hc : IsPullback u₃ (𝟙 X ≫ 𝟙 X) (r ≫ a₁) j := by
    rw [Category.comp_id]
    exact H₁₃
  have n1 := (derivedPushOpenBaseChangeNatIso u₁ (𝟙 X) a₁ j H₁).hom.naturality y
  simp only [Functor.comp_map] at n1
  have n2 := (pushIdPlus X).hom.naturality ((pullPlus (restr u₁)).map y)
  simp only [Functor.id_map] at n2
  have hu : (oSA u₁).unit.app (E.obj x) ≫ (openShriekUnitNatIso u₁).inv.app (E.obj x) = 𝟙 _ :=
    (openShriekUnitNatIso u₁).hom_inv_id_app (E.obj x)
  have n4 : (pullPlus (restr u₁)).map y ≫ (openShriekUnitNatIso u₁).inv.app (E.obj x) =
      (derivedPushOpenBaseChangeNatIso u₃ (𝟙 X) r u₁ H₃).hom.app J₃ ≫
        (pushIdPlus X).hom.app ((pullPlus (restr u₃)).obj J₃) ≫
        (openShriekUnitNatIso u₃).inv.app (E.obj x) := by
    rw [dominatedInnerIso_restr_normal]
    simp only [Category.assoc]
    rw [hu, Category.comp_id]
  have n3 := (pushIdPlus X).hom.naturality
    ((derivedPushOpenBaseChangeNatIso u₃ (𝟙 X) r u₁ H₃).hom.app J₃)
  simp only [Functor.id_map] at n3
  have c := derivedPushOpenBaseChangeNatIso_vcomp_app H₃ H₁ Hc J₃
  have g := derivedPushCompositionNatIso_id_right (𝟙 X) ((pullPlus (restr u₃)).obj J₃)
  have t := derivedPushOpenBaseChangeNatIso_congr u₃ (Category.comp_id (𝟙 X)) (r ≫ a₁) j Hc H₁₃ J₃
  rw [dominatedInnerIso_restr_normal, Functor.map_comp, Functor.map_comp,
    dominatedInnerIso_restr_normal j a₁ ha₁ u₁ H₁ E hE x]
  exact chainInner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n1 n2 n4 n3.symm c g t

end WeilConjectures.Etale
end

end
