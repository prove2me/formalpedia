-- Prove2me | solution 1 for WeilConjectures.Homological.derivedPushOpenBaseChangeNatIso_shiftCompat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:59.34003+00:00
-- url     : https://prove2.me/submissions/7a5e6a9a-3e71-47be-a093-3e5699982a8d

import Mathlib
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat
import Theorems.hex_e1.hex_6f.Thm_WeilConjectures_Homological_ShiftStep_Compat_symm
import Theorems.hex_f2.hex_9d.Thm_WeilConjectures_Homological_ShiftStep_Compat_trans
import Theorems.hex_0a.hex_02.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerRight
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_4b.hex_fa.Thm_WeilConjectures_Homological_rightDerivedCompositionNatIso_rfShift
import Theorems.hex_ce.hex_ee.Thm_WeilConjectures_Homological_rightDerivedExactNatIso_shiftCompat
import Theorems.hex_9f.hex_5d.Thm_WeilConjectures_Homological_rightDerivedOfNatIso_rfShift
import Theorems.hex_81.hex_5b.Thm_WeilConjectures_Homological_rightDerivedPostExactNatIso_shiftCompat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedPushOpenBaseChangeNatIso_shiftCompat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso derivedPushOpenBaseChangeNatIso)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Open base change for derived pushforward is compatible with the shift step -/
theorem _root_.solution {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) :
    ShiftStep.Compat
      (ShiftStep.comp (rfShift (smallEtalePushforward g)) (ShiftStep.ofCommShift (pullPlus (restr jV))))
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (restr jP))) (rfShift (smallEtalePushforward r)))
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom := by
  have : PreservesFiniteLimits (shriek jP) := RfShriek.preservesFiniteLimits_shriek jP
  have : (restr jP).PreservesInjectiveObjects := ⟨fun {_} hI ↦
    Injective.injective_of_adjoint (shriekAdj jP) _⟩
  have h3 := rightDerivedPostExactNatIso_shiftCompat (smallEtalePushforward g) (restr jV)
  have hRa : ShiftStep.Compat (rfShift (smallEtalePushforward g ⋙ restr jV))
      (rfShift (restr jP ⋙ smallEtalePushforward r))
      (rightDerivedOfNatIso (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso
        jV g r jP H.flip)).hom :=
    fun K ↦ rightDerivedOfNatIso_rfShift _ K
  have hC : ShiftStep.Compat (rfShift (restr jP ⋙ smallEtalePushforward r))
      (ShiftStep.comp (rfShift (restr jP)) (rfShift (smallEtalePushforward r)))
      (rightDerivedCompositionNatIso (restr jP) (smallEtalePushforward r)).hom := by
    intro K
    rw [ShiftStep.comp_app]
    exact rightDerivedCompositionNatIso_rfShift _ _ K
  have h4 := ShiftStep.Compat.whiskerRight (rfShift (smallEtalePushforward r))
    (rightDerivedExactNatIso_shiftCompat (restr jP))
  exact (ShiftStep.Compat.symm h3).trans (hRa.trans (hC.trans h4))

end WeilConjectures.Homological
end

end
