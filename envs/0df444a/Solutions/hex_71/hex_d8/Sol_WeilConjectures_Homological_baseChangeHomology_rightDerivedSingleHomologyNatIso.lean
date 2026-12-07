-- Prove2me | solution 1 for WeilConjectures.Homological.baseChangeHomology_rightDerivedSingleHomologyNatIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:02:04.809553+00:00
-- url     : https://prove2.me/submissions/00011b1d-4759-44f1-a262-961e50534ba5

import Mathlib
import Theorems.hex_14.hex_f9.Thm_WeilConjectures_Homological_baseChangeHomology_shiftNat
import Theorems.hex_88.hex_a3.Thm_WeilConjectures_Homological_rightDerivedSingleHomologyNatIso_succ_heq
import Theorems.hex_ca.hex_80.Thm_WeilConjectures_Homological_rightDerivedSingleHomologyNatIso_zero_heq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.baseChangeHomology_rightDerivedSingleHomologyNatIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

namespace WeilConjectures.Homological

local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat

section Lecture

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (P : A ⥤ C) [P.Additive]

end Lecture

section Pas

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

private theorem good_transport (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
    {q j j' k k' : ℤ} (hj : j = j') (hk : k = k') (N : A)
    (e : DerivedCategory.Plus.singleFunctor A j ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C k ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C q)
    (e₁ : DerivedCategory.Plus.singleFunctor A j' ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C k' ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C q) (he : HEq e e₁)
    (f : DerivedCategory.Plus.singleFunctor B j ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D k ≅
      DerivedCategory.Plus.singleFunctor B 0 ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D q)
    (f₁ : DerivedCategory.Plus.singleFunctor B j' ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D k' ≅
      DerivedCategory.Plus.singleFunctor B 0 ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D q) (hf : HEq f f₁)
    (h : L₂.map (e.hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε 0 q N =
      baseChangeHomology adj₁ adj₂ ε j k N ≫ f.hom.app (L₁.obj N)) :
    L₂.map (e₁.hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε 0 q N =
      baseChangeHomology adj₁ adj₂ ε j' k' N ≫ f₁.hom.app (L₁.obj N) := by
  subst hj hk
  cases eq_of_heq he
  cases eq_of_heq hf
  exact h

/-- The shifted reading commutes with the cohomological base change maps -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (i q : ℕ) (N : A) :
    L₂.map ((rightDerivedSingleHomologyNatIso P i q).hom.app N) ≫
        baseChangeHomology adj₁ adj₂ ε 0 q N =
      baseChangeHomology adj₁ adj₂ ε i (i + q) N ≫
        (rightDerivedSingleHomologyNatIso P' i q).hom.app (L₁.obj N) := by
  induction i with
  | zero =>
    refine good_transport adj₁ adj₂ ε (j := 0) (k := (q : ℤ)) (by simp) (by simp) N (Iso.refl _) _
      (rightDerivedSingleHomologyNatIso_zero_heq P q).symm (Iso.refl _) _
      (rightDerivedSingleHomologyNatIso_zero_heq P' q).symm ?_
    simp
  | succ i ih =>
    have key : L₂.map ((sN P (i : ℤ) ((i : ℤ) + (q : ℤ))).inv.app N) ≫
          baseChangeHomology adj₁ adj₂ ε i ((i : ℤ) + (q : ℤ)) N =
        baseChangeHomology adj₁ adj₂ ε ((i : ℤ) + 1) ((i : ℤ) + (q : ℤ) + 1) N ≫
          (sN P' (i : ℤ) ((i : ℤ) + (q : ℤ))).inv.app (L₁.obj N) := by
      rw [← cancel_epi (L₂.map ((sN P (i : ℤ) ((i : ℤ) + (q : ℤ))).hom.app N)),
        ← L₂.map_comp_assoc, Iso.hom_inv_id_app, L₂.map_id, Category.id_comp,
        reassoc_of% (baseChangeHomology_shiftNat adj₁ adj₂ ε (i : ℤ) ((i : ℤ) + (q : ℤ)) N),
        Iso.hom_inv_id_app]
      erw [Category.comp_id]
    refine good_transport adj₁ adj₂ ε (j := (i : ℤ) + 1) (k := (i : ℤ) + (q : ℤ) + 1)
      (by push_cast; ring) (by push_cast; ring) N _ _
      (rightDerivedSingleHomologyNatIso_succ_heq P i q).symm _ _
      (rightDerivedSingleHomologyNatIso_succ_heq P' i q).symm ?_
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [ih, reassoc_of% key]

end Pas

end WeilConjectures.Homological
end

end
