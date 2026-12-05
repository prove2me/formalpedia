-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleRead_comm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:22.080748+00:00
-- url     : https://prove2.me/submissions/9b4c4c64-ba38-4d13-9e07-01248b2ee329

import Mathlib
import Theorems.hex_36.hex_ac.Thm_WeilConjectures_Homological_ShiftStep_singleRead_succ_heq
import Theorems.hex_0b.hex_74.Thm_WeilConjectures_Homological_ShiftStep_singleRead_zero_heq
import Theorems.hex_89.hex_fc.Thm_WeilConjectures_Homological_ShiftStep_singleStep_comm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleRead_comm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.Homological

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {Φ Ψ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

namespace ShiftStep

private theorem read_transport (N : A)
    (f : ∀ i : ℤ, Φ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N) ⟶
      Ψ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))
    {q j j' k k' : ℤ} (hj : j = j') (hk : k = k')
    (e : DerivedCategory.Plus.singleFunctor A j ⋙ Ψ ⋙ DerivedCategory.Plus.homologyFunctor B k ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ Ψ ⋙ DerivedCategory.Plus.homologyFunctor B q)
    (e₁ : DerivedCategory.Plus.singleFunctor A j' ⋙ Ψ ⋙ DerivedCategory.Plus.homologyFunctor B k' ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ Ψ ⋙ DerivedCategory.Plus.homologyFunctor B q) (he : HEq e e₁)
    (g : DerivedCategory.Plus.singleFunctor A j ⋙ Φ ⋙ DerivedCategory.Plus.homologyFunctor B k ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ Φ ⋙ DerivedCategory.Plus.homologyFunctor B q)
    (g₁ : DerivedCategory.Plus.singleFunctor A j' ⋙ Φ ⋙ DerivedCategory.Plus.homologyFunctor B k' ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ Φ ⋙ DerivedCategory.Plus.homologyFunctor B q) (hg : HEq g g₁)
    (h : (DerivedCategory.Plus.homologyFunctor B k).map (f j) ≫ e.hom.app N =
      g.hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B q).map (f 0)) :
    (DerivedCategory.Plus.homologyFunctor B k').map (f j') ≫ e₁.hom.app N =
      g₁.hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B q).map (f 0) := by
  subst hj hk
  cases eq_of_heq he
  cases eq_of_heq hg
  exact h

/-- Naturality of the shifted reading for invertible steps -/
theorem _root_.solution (σΦ : ShiftStep Φ) (σΨ : ShiftStep Ψ) [IsIso σΦ] [IsIso σΨ] (N : A)
    (f : ∀ i : ℤ, Φ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N) ⟶
      Ψ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))
    (h : ∀ n : ℕ, CompatAt σΦ σΨ ((DerivedCategory.Plus.singleFunctor A ((n : ℤ) + 1)).obj N)
      (Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).hom.app N) ≫ f n ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).inv.app N))
      (f ((n : ℤ) + 1)))
    (n m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (f n) ≫
        (σΨ.singleRead n m).hom.app N =
      (σΦ.singleRead n m).hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map (f 0) := by
  induction n with
  | zero =>
    refine read_transport N f (j := 0) (k := (m : ℤ)) (by simp) (by simp) (Iso.refl _) _
      (singleRead_zero_heq σΨ m).symm (Iso.refl _) _ (singleRead_zero_heq σΦ m).symm ?_
    simp
  | succ n ih =>
    have key : (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ) + 1)).map (f ((n : ℤ) + 1)) ≫
          (σΨ.singleStep (n : ℤ) ((n : ℤ) + (m : ℤ))).inv.app N =
        (σΦ.singleStep (n : ℤ) ((n : ℤ) + (m : ℤ))).inv.app N ≫
          (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (f n) := by
      rw [← cancel_epi ((σΦ.singleStep (n : ℤ) ((n : ℤ) + (m : ℤ))).hom.app N),
        ← reassoc_of% (singleStep_comm σΦ σΨ N f (n : ℤ) ((n : ℤ) + (m : ℤ)) (h n)),
        Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
      erw [Category.comp_id]
    refine read_transport N f (j := (n : ℤ) + 1) (k := (n : ℤ) + (m : ℤ) + 1)
      (by push_cast; ring) (by push_cast; ring) _ _ (singleRead_succ_heq σΨ n m).symm _ _
      (singleRead_succ_heq σΦ n m).symm ?_
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% key, ih]

end ShiftStep

end WeilConjectures.Homological
end

end
