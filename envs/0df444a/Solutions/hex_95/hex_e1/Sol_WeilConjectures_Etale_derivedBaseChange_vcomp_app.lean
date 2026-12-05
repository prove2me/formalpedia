-- Prove2me | solution 1 for WeilConjectures.Etale.derivedBaseChange_vcomp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:35.059169+00:00
-- url     : https://prove2.me/submissions/c837322a-1961-45a9-ae66-5525d74ca69a

import Mathlib
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_4d.hex_c2.Thm_WeilConjectures_Etale_derivedPushExchange_hom_eq
import Theorems.hex_e9.hex_f3.Thm_WeilConjectures_Homological_mateEquiv_symm_vcomp_whisker_app
import Theorems.hex_c4.hex_1e.Thm_WeilConjectures_Homological_pseudofunctorExchange_vcomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedBaseChange_vcomp_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateWhisker

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]

end MateWhisker

section MateVComp

open TwoSquare

variable {A₁ A₂ B₁ B₂ C₁ C₂ : Type*}
  [Category* A₁]
  [Category* A₂]
  [Category* B₁]
  [Category* B₂]
  [Category* C₁]
  [Category* C₂]

end MateVComp

section Pseudofunctor

universe u v w w'

variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  (P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y))
  (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g)

variable {P c}

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)

namespace WeilConjectures.Etale

open WeilConjectures.Homological WeilConjectures.Etale.DerivedPushCocycle

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

/-- Vertical composition of derived base change maps, componentwise -/
theorem _root_.solution (w₁ : gX ≫ r = r' ≫ gY) (w₂ : gY ≫ q = q' ≫ g)
    (w : gX ≫ (r ≫ q) = (r' ≫ q') ≫ g) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPull g).map ((derivedPushCompositionNatIso r q).hom.app K) ≫
        (derivedBaseChange w₂).app ((derivedPush r).obj K) ≫
          (derivedPush q').map ((derivedBaseChange w₁).app K) =
      (derivedBaseChange w).app K ≫
        (derivedPushCompositionNatIso r' q').hom.app ((derivedPull gX).obj K) := by
  refine mateEquiv_symm_vcomp_whisker_app (derivedPullPushAdjunction gX)
    (derivedPullPushAdjunction gY) (derivedPullPushAdjunction g) (derivedPushExchange w₁).hom
    (derivedPushExchange w₂).hom (derivedPushExchange w).hom
    (derivedPushCompositionNatIso r q).hom (derivedPushCompositionNatIso r' q').hom ?_ K
  rw [derivedPushExchange_hom_eq, derivedPushExchange_hom_eq, derivedPushExchange_hom_eq]
  exact pseudofunctorExchange_vcomp (D := fun X ↦ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (P := fun m ↦ derivedPush m) (c := fun f g ↦ derivedPushCompositionNatIso f g)
    (fun r q p ↦ derivedPushCompositionNatIso_assoc r q p) w₁ w₂ w

end WeilConjectures.Etale
end

end
