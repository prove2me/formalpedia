-- Prove2me | solution 1 for WeilConjectures.Homological.shriekPushId_shiftCompat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:24:10.190806+00:00
-- url     : https://prove2.me/submissions/652dcbf8-58b2-4cdf-b535-191d3a5d1fdc

import Mathlib
import Theorems.hex_4f.hex_a9.Thm_WeilConjectures_Homological_ShiftStep_Compat_leftUnitor
import Theorems.hex_b2.hex_92.Thm_WeilConjectures_Homological_ShiftStep_Compat_of_natTransCommShift
import Theorems.hex_e1.hex_6f.Thm_WeilConjectures_Homological_ShiftStep_Compat_symm
import Theorems.hex_f2.hex_9d.Thm_WeilConjectures_Homological_ShiftStep_Compat_trans
import Theorems.hex_0a.hex_02.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerRight
import Theorems.hex_60.hex_21.Thm_WeilConjectures_Homological_ShiftStep_id_app
import Theorems.hex_70.hex_66.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_app
import Theorems.hex_cb.hex_12.Thm_WeilConjectures_Homological_pullPlusIdentityNatIso_commShift
import Theorems.hex_ce.hex_ee.Thm_WeilConjectures_Homological_rightDerivedExactNatIso_shiftCompat
import Theorems.hex_9f.hex_5d.Thm_WeilConjectures_Homological_rightDerivedOfNatIso_rfShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.shriekPushId_shiftCompat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

/-- The identification $R(1_X,1_X)_!\cong\mathrm{id}$ is compatible with the shift step -/
theorem _root_.solution (X : Scheme.{0}) :
    ShiftStep.Compat
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (𝟙 X)))) (rfShift (smallEtalePushforward (𝟙 X))))
      (ShiftStep.id _) (WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom := by
  let A := SmallEtaleAbelianSheaf X
  let c := WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso A
  have hid : ShiftStep.ofCommShift (𝟭 (DerivedCategory.Plus A)) = ShiftStep.id _ := by
    ext K
    rw [ShiftStep.ofCommShift_app, ShiftStep.id_app]
    simp [Functor.commShiftIso_id_hom_app]
  have hc : ShiftStep.Compat (ShiftStep.ofCommShift (pullPlus (𝟭 A))) (ShiftStep.id _) c.hom := by
    have := pullPlusIdentityNatIso_commShift A
    rw [← hid]
    exact ShiftStep.Compat.of_natTransCommShift _
  have hR1 : ShiftStep.Compat (rfShift (shriek (𝟙 X))) (rfShift (𝟭 A))
      (rightDerivedOfNatIso (WeilConjectures.Etale.shriekIdIso X)).hom :=
    fun K ↦ rightDerivedOfNatIso_rfShift _ K
  have hR2 : ShiftStep.Compat (rfShift (smallEtalePushforward (𝟙 X))) (rfShift (𝟭 A))
      (rightDerivedOfNatIso (smallEtalePushforwardId X)).hom :=
    fun K ↦ rightDerivedOfNatIso_rfShift _ K
  have hE := rightDerivedExactNatIso_shiftCompat (𝟭 A)
  have ha := (ShiftStep.Compat.symm (rightDerivedExactNatIso_shiftCompat (shriek (𝟙 X)))).trans
    (hR1.trans (hE.trans hc))
  have hb := hR2.trans (hE.trans hc)
  exact (ShiftStep.Compat.whiskerRight (rfShift (smallEtalePushforward (𝟙 X))) ha).trans
    ((ShiftStep.Compat.leftUnitor _).trans hb)

end WeilConjectures.Homological
end

end
