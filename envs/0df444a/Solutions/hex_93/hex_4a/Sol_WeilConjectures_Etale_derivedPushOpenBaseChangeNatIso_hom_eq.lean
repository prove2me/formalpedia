-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:47.043151+00:00
-- url     : https://prove2.me/submissions/f76bb139-7379-4eb6-b48c-ed3d61b4c62d

import Mathlib
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj
import Theorems.hex_77.hex_61.Thm_WeilConjectures_Etale_openBaseChange_eq_abs
import Theorems.hex_02.hex_54.Thm_WeilConjectures_Etale_restrCartesian_mateEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_hom_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological


open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)


namespace WeilConjectures.Homological

section MateUnit

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}
  {H : D ⥤ F}

end MateUnit

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

section Aux

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]

variable [EnoughInjectives B]

end Aux

section Faisceaux

variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

end Faisceaux

section Abstrait

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives C]
  [EnoughInjectives D]
  {F : A ⥤ B}
  {J : B ⥤ D}
  {I : A ⥤ C}
  {G : C ⥤ D}
  {RI : C ⥤ A}
  {RJ : D ⥤ B}
  [F.Additive]
  [J.Additive]
  [I.Additive]
  [G.Additive]
  [RI.Additive]
  [RJ.Additive]
  [PreservesFiniteLimits J]
  [PreservesFiniteColimits J]
  [PreservesFiniteLimits I]
  [PreservesFiniteColimits I]
  [I.PreservesInjectiveObjects]
  [RI.PreservesInjectiveObjects]
  [G.PreservesInjectiveObjects]
  [F.PreservesInjectiveObjects]

end Abstrait

variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

/-- The derived open base change isomorphism is the derived base change map -/
theorem _root_.solution :
    (derivedPushOpenBaseChangeNatIso jP r g jV H).hom = restrBaseChange H.w := by
  let _ : PreservesFiniteLimits (shriek jP) := RfShriek.preservesFiniteLimits_shriek jP
  let _ : (restr jP).PreservesInjectiveObjects := ⟨fun {_} hI ↦
    Injective.injective_of_adjoint (shriekAdj jP) _⟩
  exact openBaseChange_eq_abs (restrAdj jP) (restrAdj jV) (smallEtalePushforwardExchange H.w)
    (restrCartesianPushforwardIso jV g r jP H.flip) (restrCartesian_mateEquiv jP r g jV H)

end WeilConjectures.Etale
end

end
