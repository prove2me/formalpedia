-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleRead_pullPlus
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:26.090526+00:00
-- url     : https://prove2.me/submissions/693c577e-c726-402a-ae39-d006bd0d5720

import Mathlib
import Definitions.hex_1c.hex_15.Def_WeilConjectures_Homological_ShiftStep_IsIsoRfShift
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_70.hex_66.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_app
import Theorems.hex_36.hex_ac.Thm_WeilConjectures_Homological_ShiftStep_singleRead_succ_heq
import Theorems.hex_0b.hex_74.Thm_WeilConjectures_Homological_ShiftStep_singleRead_zero_heq
import Theorems.hex_a4.hex_51.Thm_WeilConjectures_Homological_ShiftStep_singleStep_hom_app
import Theorems.hex_01.hex_ec.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_shift
import Theorems.hex_88.hex_a3.Thm_WeilConjectures_Homological_rightDerivedSingleHomologyNatIso_succ_heq
import Theorems.hex_ca.hex_80.Thm_WeilConjectures_Homological_rightDerivedSingleHomologyNatIso_zero_heq
import Theorems.hex_fa.hex_c0.Thm_WeilConjectures_Homological_rightDerivedSingleShiftNat_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleRead_pullPlus`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso rightDerivedSingleHomologyNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

namespace WeilConjectures.Homological

local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat

namespace ShiftStep

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A'] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B] [EnoughInjectives A']

omit [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B] [EnoughInjectives A'] [Abelian A]
  [Abelian A'] [Abelian B] in
private lemma chainI {E : Type*} [Category* E] {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Z₁ : E}
    (x : X₀ ⟶ Y₁) (y : Y₁ ⟶ Y₂) (u : Y₂ ⟶ X₂) (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (z : Y₂ ⟶ Y₃) (v : Y₃ ⟶ X₃) (d : X₃ ⟶ X₄) (s : Y₃ ⟶ Z₁) (t : Z₁ ⟶ X₄)
    (hs : x ≫ y ≫ u = a ≫ b) (hr : u ≫ c = z ≫ v) (hn : v ≫ d = s ≫ t) :
    a ≫ b ≫ c ≫ d = x ≫ y ≫ z ≫ s ≫ t := by
  rw [← hn, ← reassoc_of% hr, reassoc_of% hs]

private theorem pp_step (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : A' ⥤ B) [F.Additive] (N : A) (i k : ℤ) :
    (DerivedCategory.Plus.homologyFunctor B k).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G i).hom.app N)) ≫ (sN F i k).hom.app (G.obj N) =
      (ShiftStep.singleStep (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus G)) (rfShift F)) i k).hom.app N ≫
        (DerivedCategory.Plus.homologyFunctor B (k + 1)).map (F.rightDerivedFunctorPlus.map
          ((exactPlusSingleNatIso G (i + 1)).hom.app N)) := by
  let K := (DerivedCategory.Plus.singleFunctor A (i + 1)).obj N
  have hs := exactPlusSingleNatIso_shift G 1 i (i + 1) (by omega) N
  have hs' : (pullPlus G).map
        (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N) ≫
      ((pullPlus G).commShiftIso (1 : ℤ)).hom.app K ≫
      ((exactPlusSingleNatIso G (i + 1)).hom.app N)⟦(1 : ℤ)⟧' =
      (exactPlusSingleNatIso G i).hom.app N ≫
        ((DerivedCategory.Plus.singleFunctors A').shiftIso 1 i (i + 1) (by omega)).inv.app (G.obj N) := by
    rw [← cancel_epi ((pullPlus G).map
      (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).hom.app N)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% hs, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hs'' := congrArg (fun g => (DerivedCategory.Plus.homologyFunctor B k).map
    (F.rightDerivedFunctorPlus.map g)) hs'
  simp only [Functor.map_comp] at hs''
  have hr := (rfShift F).naturality ((exactPlusSingleNatIso G (i + 1)).hom.app N)
  simp only [Functor.comp_map] at hr
  have hr'' : (DerivedCategory.Plus.homologyFunctor B k).map (F.rightDerivedFunctorPlus.map
        (((exactPlusSingleNatIso G (i + 1)).hom.app N)⟦(1 : ℤ)⟧')) ≫
      (DerivedCategory.Plus.homologyFunctor B k).map
        ((rfShift F).app ((DerivedCategory.Plus.singleFunctor A' (i + 1)).obj (G.obj N))) =
      (DerivedCategory.Plus.homologyFunctor B k).map ((rfShift F).app ((pullPlus G).obj K)) ≫
        (DerivedCategory.Plus.homologyFunctor B k).map
          ((F.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso G (i + 1)).hom.app N))⟦(1 : ℤ)⟧') := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (DerivedCategory.Plus.homologyFunctor B k).map hr
  have hn : (DerivedCategory.Plus.homologyFunctor B k).map
        ((F.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso G (i + 1)).hom.app N))⟦(1 : ℤ)⟧') ≫
      ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 k (k + 1) (by omega)).hom.app
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A' (i + 1)).obj (G.obj N))) =
      ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 k (k + 1) (by omega)).hom.app
          (F.rightDerivedFunctorPlus.obj ((pullPlus G).obj K)) ≫
        (DerivedCategory.Plus.homologyFunctor B (k + 1)).map (F.rightDerivedFunctorPlus.map
          ((exactPlusSingleNatIso G (i + 1)).hom.app N)) :=
    ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 k (k + 1) (by omega)).hom.naturality _
  rw [rightDerivedSingleShiftNat_hom_app, singleStep_hom_app, ShiftStep.comp_app, ShiftStep.ofCommShift_app]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  exact chainI _ _ _ _ _ _ _ _ _ _ _ hs'' hr'' hn

private theorem pp_transport (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : A' ⥤ B) [F.Additive] (N : A) {q j j' k k' : ℤ} (hj : j = j') (hk : k = k')
    (e : DerivedCategory.Plus.singleFunctor A j ⋙ (pullPlus G ⋙ F.rightDerivedFunctorPlus) ⋙
        DerivedCategory.Plus.homologyFunctor B k ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ (pullPlus G ⋙ F.rightDerivedFunctorPlus) ⋙
        DerivedCategory.Plus.homologyFunctor B q)
    (e₁ : DerivedCategory.Plus.singleFunctor A j' ⋙ (pullPlus G ⋙ F.rightDerivedFunctorPlus) ⋙
        DerivedCategory.Plus.homologyFunctor B k' ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ (pullPlus G ⋙ F.rightDerivedFunctorPlus) ⋙
        DerivedCategory.Plus.homologyFunctor B q) (he : HEq e e₁)
    (g : DerivedCategory.Plus.singleFunctor A' j ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor B k ≅
      DerivedCategory.Plus.singleFunctor A' 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor B q)
    (g₁ : DerivedCategory.Plus.singleFunctor A' j' ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor B k' ≅
      DerivedCategory.Plus.singleFunctor A' 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor B q) (hg : HEq g g₁)
    (h : (DerivedCategory.Plus.homologyFunctor B k).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G j).hom.app N)) ≫ g.hom.app (G.obj N) =
      e.hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B q).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G 0).hom.app N))) :
    (DerivedCategory.Plus.homologyFunctor B k').map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G j').hom.app N)) ≫ g₁.hom.app (G.obj N) =
      e₁.hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B q).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G 0).hom.app N)) := by
  subst hj hk
  cases eq_of_heq he
  cases eq_of_heq hg
  exact h

/-- Reading of the step of $RF\circ G^+$ for an exact $G$ -/
theorem _root_.solution (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : A' ⥤ B) [F.Additive] (N : A) (n m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G (n : ℤ)).hom.app N)) ≫
      (rightDerivedSingleHomologyNatIso F n m).hom.app (G.obj N) =
    (ShiftStep.singleRead (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus G)) (rfShift F)) n m).hom.app N ≫
      (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G 0).hom.app N)) := by
  induction n with
  | zero =>
    refine pp_transport G F N (j := 0) (k := (m : ℤ)) (by simp) (by simp) (Iso.refl _) _
      (singleRead_zero_heq _ m).symm (Iso.refl _) _ (rightDerivedSingleHomologyNatIso_zero_heq F m).symm ?_
    simp
  | succ n ih =>
    have key : (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ) + 1)).map
          (F.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso G ((n : ℤ) + 1)).hom.app N)) ≫
          (sN F (n : ℤ) ((n : ℤ) + (m : ℤ))).inv.app (G.obj N) =
        (ShiftStep.singleStep (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus G)) (rfShift F)) (n : ℤ)
            ((n : ℤ) + (m : ℤ))).inv.app N ≫
          (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map
            (F.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso G (n : ℤ)).hom.app N)) := by
      rw [← cancel_epi ((ShiftStep.singleStep (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus G)) (rfShift F))
          (n : ℤ) ((n : ℤ) + (m : ℤ))).hom.app N),
        ← reassoc_of% (pp_step G F N (n : ℤ) ((n : ℤ) + (m : ℤ))),
        Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
      erw [Category.comp_id]
    refine pp_transport G F N (j := (n : ℤ) + 1) (k := (n : ℤ) + (m : ℤ) + 1)
      (by push_cast; ring) (by push_cast; ring) _ _ (singleRead_succ_heq _ n m).symm _ _
      (rightDerivedSingleHomologyNatIso_succ_heq F n m).symm ?_
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% key, ih]

end ShiftStep

end WeilConjectures.Homological
end

end
