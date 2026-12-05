-- Prove2me | solution 1 for WeilConjectures.Etale.restrBaseChange_vcomp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:58.50251+00:00
-- url     : https://prove2.me/submissions/c4e9bbac-49c3-4c74-9476-6e4d4611488c

import Mathlib
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_4d.hex_c2.Thm_WeilConjectures_Etale_derivedPushExchange_hom_eq
import Theorems.hex_e9.hex_f3.Thm_WeilConjectures_Homological_mateEquiv_symm_vcomp_whisker_app
import Theorems.hex_c4.hex_1e.Thm_WeilConjectures_Homological_pseudofunctorExchange_vcomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrBaseChange_vcomp_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological WeilConjectures.Etale.DerivedPushCocycle
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

/-- The restriction base change map is transitive for vertical composition -/
theorem _root_.solution [Etale gX] [Etale gY] [Etale g] (w₁ : gX ≫ r = r' ≫ gY) (w₂ : gY ≫ q = q' ≫ g)
    (w : gX ≫ (r ≫ q) = (r' ≫ q') ≫ g) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (restr g)).map ((derivedPushCompositionNatIso r q).hom.app K) ≫
        (restrBaseChange w₂).app ((derivedPush r).obj K) ≫
          (derivedPush q').map ((restrBaseChange w₁).app K) =
      (restrBaseChange w).app K ≫
        (derivedPushCompositionNatIso r' q').hom.app ((pullPlus (restr gX)).obj K) := by
  refine mateEquiv_symm_vcomp_whisker_app (restrDerivedAdj gX) (restrDerivedAdj gY)
    (restrDerivedAdj g) (derivedPushExchange w₁).hom (derivedPushExchange w₂).hom
    (derivedPushExchange w).hom (derivedPushCompositionNatIso r q).hom
    (derivedPushCompositionNatIso r' q').hom ?_ K
  rw [derivedPushExchange_hom_eq, derivedPushExchange_hom_eq, derivedPushExchange_hom_eq]
  exact pseudofunctorExchange_vcomp (D := fun X ↦ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (P := fun m ↦ derivedPush m) (c := fun f g ↦ derivedPushCompositionNatIso f g)
    (fun r q p ↦ derivedPushCompositionNatIso_assoc r q p) w₁ w₂ w

end WeilConjectures.Etale
end

end
