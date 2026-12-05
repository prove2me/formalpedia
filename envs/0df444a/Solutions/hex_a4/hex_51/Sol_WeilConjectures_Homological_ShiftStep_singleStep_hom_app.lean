-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleStep_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:36.747969+00:00
-- url     : https://prove2.me/submissions/a80538cc-582d-4457-905d-81e55d068bd7

import Mathlib
import Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleStep_hom_app`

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

/-- Components of the one-step shifted identification -/
theorem _root_.solution (σ : ShiftStep Φ) [IsIso σ] (i q : ℤ) (N : A) :
    (σ.singleStep i q).hom.app N =
      (DerivedCategory.Plus.homologyFunctor B q).map (Φ.map
          (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N)) ≫
        (DerivedCategory.Plus.homologyFunctor B q).map
          (σ.app ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
        ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 q (q + 1) (by omega)).hom.app
          (Φ.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) := by
  simp [ShiftStep.singleStep]

end ShiftStep

end WeilConjectures.Homological
end

end
