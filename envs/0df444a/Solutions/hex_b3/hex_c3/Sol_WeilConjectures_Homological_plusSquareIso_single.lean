-- Prove2me | solution 1 for WeilConjectures.Homological.plusSquareIso_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:12:05.492247+00:00
-- url     : https://prove2.me/submissions/9a2ccc6f-e60c-4e71-8d4e-0dc37228b543

import Mathlib
import Theorems.hex_f6.hex_3f.Thm_WeilConjectures_Homological_derivedSingle_square
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
import Theorems.hex_bd.hex_48.Thm_WeilConjectures_Homological_plusSquareIso_hom_iota

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.plusSquareIso_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)

namespace WeilConjectures.Homological

section ShortComplexComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end ShortComplexComp

section Cochain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]


end Cochain

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section DerivedFun

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]


end DerivedFun

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end Carre

section CarreSingle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


/-- A square of exact functors on single complexes in $D^+$ -/
theorem _root_.solution (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (n : ℤ) (X : A) :
    (plusSquareIso α).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj X) ≫
        (pullPlus F₄).map ((exactPlusSingleNatIso F₃ n).hom.app X) ≫
        (exactPlusSingleNatIso F₄ n).hom.app (F₃.obj X) =
      (pullPlus F₂).map ((exactPlusSingleNatIso F₁ n).hom.app X) ≫
        (exactPlusSingleNatIso F₂ n).hom.app (F₁.obj X) ≫
        (DerivedCategory.Plus.singleFunctor D n).map (α.hom.app X) := by
  refine (ObjectProperty.fullyFaithfulι _).map_injective ?_
  simp only [Functor.map_comp]
  rw [WeilConjectures.Homological.plusSquareIso_hom_iota, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]
  have h4 : DerivedCategory.Plus.ι.map ((pullPlus F₄).map ((exactPlusSingleNatIso F₃ n).hom.app X)) =
      F₄.mapDerivedCategory.map ((F₃.mapDerivedCategorySingleFunctor n).hom.app X) := by
    rw [← WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]; rfl
  have h2 : DerivedCategory.Plus.ι.map ((pullPlus F₂).map ((exactPlusSingleNatIso F₁ n).hom.app X)) =
      F₂.mapDerivedCategory.map ((F₁.mapDerivedCategorySingleFunctor n).hom.app X) := by
    rw [← WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]; rfl
  rw [h4, h2]
  exact derivedSingle_square α n X

end CarreSingle

end WeilConjectures.Homological
end

end
