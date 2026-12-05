-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_eqToIso_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:37.318818+00:00
-- url     : https://prove2.me/submissions/1cae091f-2c32-4539-9e6a-5668ef8a887c

import Mathlib
import Theorems.hex_69.hex_7c.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_refl

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_eqToIso_pushforward`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

section Schemes

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The derived transport along an equality of morphisms -/
theorem _root_.solution {X S : Scheme.{0}} {u v : X ⟶ S} (h : u = v) :
    (rightDerivedOfNatIso (eqToIso (congrArg smallEtalePushforward h))).hom =
      eqToHom (congrArg (fun m ↦ derivedPush m) h) := by
  subst h
  rw [eqToIso_refl, rightDerivedOfNatIso_refl, Iso.refl_hom, eqToHom_refl]

end Schemes

end WeilConjectures.Etale.DerivedPushCocycle
end

end
