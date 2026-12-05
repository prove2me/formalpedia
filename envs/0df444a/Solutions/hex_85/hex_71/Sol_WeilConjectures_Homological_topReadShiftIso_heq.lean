-- Prove2me | solution 1 for WeilConjectures.Homological.topReadShiftIso_heq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:46.504801+00:00
-- url     : https://prove2.me/submissions/63721344-a0c2-4c81-a768-7ffac0778a6d

import Mathlib
import Definitions.hex_07.hex_5a.Def_WeilConjectures_Homological_TopReadShiftIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.topReadShiftIso_heq`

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
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)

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

omit [EnoughInjectives B] [EnoughInjectives D] [R₁.PreservesInjectiveObjects]
  [P'.PreservesInjectiveObjects] in
/-- The top reading shift identification is the reading of the right derived functor -/
theorem _root_.solution (F : A ⥤ C) [F.Additive] (e d : ℕ) :
    HEq (topReadShiftIso F e d) (rightDerivedSingleHomologyNatIso F e (2 * d)) := by
  delta topReadShiftIso
  dsimp only
  rw [eq_mp_eq_cast]
  exact cast_heq _ _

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
