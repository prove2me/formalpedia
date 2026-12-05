-- Prove2me | solution 1 for WeilConjectures.Homological.baseChangeHomology_topReadShiftIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:29:48.48981+00:00
-- url     : https://prove2.me/submissions/3ad88a22-bec5-4fb5-a709-c454c7238114

import Mathlib
import Theorems.hex_71.hex_d8.Thm_WeilConjectures_Homological_baseChangeHomology_rightDerivedSingleHomologyNatIso
import Theorems.hex_85.hex_71.Thm_WeilConjectures_Homological_topReadShiftIso_heq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.baseChangeHomology_topReadShiftIso`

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


namespace WeilConjectures.Homological

section Abstrait

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

private theorem transport2 (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
    {j k k' q q' : ℤ} (hk : k = k') (hq : q = q') (N : A)
    (e : DerivedCategory.Plus.singleFunctor A j ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C k ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C q)
    (e₁ : DerivedCategory.Plus.singleFunctor A j ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C k' ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C q') (he : HEq e e₁)
    (f : DerivedCategory.Plus.singleFunctor B j ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D k ≅
      DerivedCategory.Plus.singleFunctor B 0 ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D q)
    (f₁ : DerivedCategory.Plus.singleFunctor B j ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D k' ≅
      DerivedCategory.Plus.singleFunctor B 0 ⋙ P'.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D q') (hf : HEq f f₁)
    (h : L₂.map (e.hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε 0 q N =
      baseChangeHomology adj₁ adj₂ ε j k N ≫ f.hom.app (L₁.obj N)) :
    L₂.map (e₁.hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε 0 q' N =
      baseChangeHomology adj₁ adj₂ ε j k' N ≫ f₁.hom.app (L₁.obj N) := by
  subst hk hq
  cases eq_of_heq he
  cases eq_of_heq hf
  exact h

/-- The top reading shift identification commutes with the cohomological base change maps -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (e d : ℕ) (N : A) :
    L₂.map ((topReadShiftIso P e d).hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε 0 (2 * (d : ℤ)) N =
      baseChangeHomology adj₁ adj₂ ε e ((e : ℤ) + 2 * (d : ℤ)) N ≫
        (topReadShiftIso P' e d).hom.app (L₁.obj N) := by
  have he : (((2 * d : ℕ) : ℤ)) = 2 * (d : ℤ) := by push_cast; rfl
  exact transport2 adj₁ adj₂ ε (by rw [he]) he N _ _ (topReadShiftIso_heq P e d).symm _ _
    (topReadShiftIso_heq P' e d).symm
    (baseChangeHomology_rightDerivedSingleHomologyNatIso adj₁ adj₂ ε e (2 * d) N)

end Abstrait

end WeilConjectures.Homological

namespace WeilConjectures.Etale

variable {X P S X' P' S' : Scheme.{0}}
  {j : X ⟶ P}
  [IsOpenImmersion j]
  {j' : X' ⟶ P'}
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end
