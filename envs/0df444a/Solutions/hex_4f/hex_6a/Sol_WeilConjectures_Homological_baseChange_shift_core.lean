-- Prove2me | solution 1 for WeilConjectures.Homological.baseChange_shift_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:54.486506+00:00
-- url     : https://prove2.me/submissions/45246c35-bd1b-4bdc-abd1-874c747f8620

import Mathlib
import Theorems.hex_2a.hex_46.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_shift
import Theorems.hex_01.hex_ec.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_shift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.baseChange_shift_core`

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
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)


namespace WeilConjectures.Homological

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

omit [Abelian A] [Abelian B] [Abelian C] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A] [EnoughInjectives B]
  [EnoughInjectives D] [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive]
  [P'.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁] [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂] [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects] in
private lemma chainC {E : Type*} [Category* E] {X₀ X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ Y₄ Z₁ : E}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (x : X₃ ⟶ X₄) (y : X₄ ⟶ X₅) (θn : X₁ ⟶ Y₁)
    (r₁ : Y₁ ⟶ Y₂) (rf : Y₂ ⟶ X₄) (re : Y₂ ⟶ Z₁) (rf₂ : Z₁ ⟶ X₅) (θi : X₀ ⟶ Y₃) (r₀ : Y₃ ⟶ Y₁)
    (u : Y₃ ⟶ Y₄) (v : Y₄ ⟶ Z₁) (hθ : θn ≫ r₁ ≫ rf = b ≫ c ≫ x) (hr : re ≫ rf₂ = rf ≫ y)
    (hn : a ≫ θn = θi ≫ r₀) (hs : r₀ ≫ r₁ ≫ re = u ≫ v) :
    a ≫ b ≫ c ≫ x ≫ y = θi ≫ u ≫ v ≫ rf₂ := by
  rw [← reassoc_of% hθ, ← hr, reassoc_of% hn, reassoc_of% hs]

/-- Core identity: the derived base change map and the shift of single complexes -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (i : ℤ)
    (N : A) :
    (pullPlus L₂).map (P.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N)) ≫
      (pullPlus L₂).map ((rfShift P).app ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
      ((pullPlus L₂).commShiftIso (1 : ℤ)).hom.app
        (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
      ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app
          ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N) ≫
        P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ (i + 1)).hom.app N))⟦(1 : ℤ)⟧' =
    (exactLeftDerivedBaseChange adj₁ adj₂ ε).app ((DerivedCategory.Plus.singleFunctor A i).obj N) ≫
      P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ i).hom.app N) ≫
      P'.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.singleFunctors B).shiftIso 1 i (i + 1) (by omega)).inv.app (L₁.obj N)) ≫
      (rfShift P').app ((DerivedCategory.Plus.singleFunctor B (i + 1)).obj (L₁.obj N)) := by
  let K := (DerivedCategory.Plus.singleFunctor A (i + 1)).obj N
  have hθ := exactLeftDerivedBaseChange_shift adj₁ adj₂ ε K
  have hn := (exactLeftDerivedBaseChange adj₁ adj₂ ε).naturality
    (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N)
  simp only [Functor.comp_map] at hn
  have hr := (rfShift P').naturality ((exactPlusSingleNatIso L₁ (i + 1)).hom.app N)
  simp only [Functor.comp_map] at hr
  have hs := exactPlusSingleNatIso_shift L₁ 1 i (i + 1) (by omega) N
  have hs' : (pullPlus L₁).map
        (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N) ≫
      ((pullPlus L₁).commShiftIso (1 : ℤ)).hom.app K ≫
      ((exactPlusSingleNatIso L₁ (i + 1)).hom.app N)⟦(1 : ℤ)⟧' =
      (exactPlusSingleNatIso L₁ i).hom.app N ≫
        ((DerivedCategory.Plus.singleFunctors B).shiftIso 1 i (i + 1) (by omega)).inv.app (L₁.obj N) := by
    rw [← cancel_epi ((pullPlus L₁).map
      (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).hom.app N)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% hs, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hs'' := congrArg P'.rightDerivedFunctorPlus.map hs'
  simp only [Functor.map_comp] at hs''
  rw [Functor.map_comp]
  exact chainC _ _ _ _ _ _ _ _ _ _ _ _ _ _ hθ hr hn hs''

end Pas

end WeilConjectures.Homological
end

end
