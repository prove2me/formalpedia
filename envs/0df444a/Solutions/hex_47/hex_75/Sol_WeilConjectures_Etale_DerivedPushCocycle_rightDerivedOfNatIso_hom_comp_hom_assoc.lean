-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_hom_comp_hom_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:50.859341+00:00
-- url     : https://prove2.me/submissions/665d8ff9-5e7c-43cb-8741-bffb76f61778

import Mathlib
import Theorems.hex_3b.hex_d4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_trans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_hom_comp_hom_assoc`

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

omit [EnoughInjectives B] in
/-- Composition of induced isomorphisms of right derived functors, with a tail -/
theorem _root_.solution {F G H : A ⥤ B} [F.Additive] [G.Additive]
    [H.Additive] (a : F ≅ G) (b : G ≅ H) {T : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    (h : H.rightDerivedFunctorPlus ⟶ T) :
    (rightDerivedOfNatIso a).hom ≫ (rightDerivedOfNatIso b).hom ≫ h =
      (rightDerivedOfNatIso (a ≪≫ b)).hom ≫ h := by
  rw [rightDerivedOfNatIso_trans, Iso.trans_hom, Category.assoc]

end WeilConjectures.Etale.DerivedPushCocycle
end

end
