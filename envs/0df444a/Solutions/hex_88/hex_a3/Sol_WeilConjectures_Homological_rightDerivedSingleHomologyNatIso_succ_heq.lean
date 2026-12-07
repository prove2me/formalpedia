-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedSingleHomologyNatIso_succ_heq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:05.485479+00:00
-- url     : https://prove2.me/submissions/66938320-81d9-4ec0-8398-0954f1426f28

import Mathlib
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedSingleHomologyNatIso_succ_heq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

namespace WeilConjectures.Homological

local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat

section Lecture

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (P : A ⥤ C) [P.Additive]

/-- Recursive description of the reading of a right derived functor -/
theorem _root_.solution (i q : ℕ) :
    HEq (rightDerivedSingleHomologyNatIso P (i + 1) q)
      ((sN P (i : ℤ) ((i : ℤ) + (q : ℤ))).symm ≪≫ rightDerivedSingleHomologyNatIso P i q) := by
  delta rightDerivedSingleHomologyNatIso
  rw [Nat.recAux_succ]
  exact cast_heq _ _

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

end Pas

end WeilConjectures.Homological
end

end
