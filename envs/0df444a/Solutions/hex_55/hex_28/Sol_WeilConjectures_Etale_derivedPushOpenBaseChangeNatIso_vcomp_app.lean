-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_vcomp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:29:34.18862+00:00
-- url     : https://prove2.me/submissions/dce38763-934c-4194-90c2-4075d0a92050

import Mathlib
import Theorems.hex_93.hex_4a.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_hom_eq
import Theorems.hex_93.hex_9e.Thm_WeilConjectures_Etale_restrBaseChange_vcomp_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_vcomp_app`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso derivedPushOpenBaseChangeNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

/-- The derived open base change isomorphism is transitive for vertical composition -/
theorem _root_.solution [IsOpenImmersion gX] [IsOpenImmersion gY]
    [IsOpenImmersion g] (H₁ : IsPullback gX r' r gY) (H₂ : IsPullback gY q' q g)
    (H : IsPullback gX (r' ≫ q') (r ≫ q) g)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (restr g)).map ((derivedPushCompositionNatIso r q).hom.app K) ≫
        (derivedPushOpenBaseChangeNatIso gY q' q g H₂).hom.app ((derivedPush r).obj K) ≫
          (derivedPush q').map ((derivedPushOpenBaseChangeNatIso gX r' r gY H₁).hom.app K) =
      (derivedPushOpenBaseChangeNatIso gX (r' ≫ q') (r ≫ q) g H).hom.app K ≫
        (derivedPushCompositionNatIso r' q').hom.app ((pullPlus (restr gX)).obj K) := by
  rw [derivedPushOpenBaseChangeNatIso_hom_eq, derivedPushOpenBaseChangeNatIso_hom_eq,
    derivedPushOpenBaseChangeNatIso_hom_eq]
  exact restrBaseChange_vcomp_app H₁.w H₂.w H.w K

end WeilConjectures.Etale
end

end
