-- Prove2me | solution 1 for WeilConjectures.Homological.lerayOpenRestrict_shiftCompat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:40.147457+00:00
-- url     : https://prove2.me/submissions/6809202d-7a5b-4c35-82e2-7850fa0ef3d0

import Mathlib
import Theorems.hex_e9.hex_bb.Thm_WeilConjectures_Homological_ShiftStep_Compat_associator
import Theorems.hex_4f.hex_a9.Thm_WeilConjectures_Homological_ShiftStep_Compat_leftUnitor
import Theorems.hex_b2.hex_92.Thm_WeilConjectures_Homological_ShiftStep_Compat_of_natTransCommShift
import Theorems.hex_e1.hex_6f.Thm_WeilConjectures_Homological_ShiftStep_Compat_symm
import Theorems.hex_f2.hex_9d.Thm_WeilConjectures_Homological_ShiftStep_Compat_trans
import Theorems.hex_ce.hex_25.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerLeft
import Theorems.hex_0a.hex_02.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerRight
import Theorems.hex_60.hex_21.Thm_WeilConjectures_Homological_ShiftStep_id_app
import Theorems.hex_70.hex_66.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_app
import Theorems.hex_7e.hex_70.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_comp
import Theorems.hex_6b.hex_09.Thm_WeilConjectures_Homological_derivedPushOpenBaseChangeNatIso_shiftCompat
import Theorems.hex_4e.hex_44.Thm_WeilConjectures_Homological_openShriekAdjunction_commShift
import Theorems.hex_9b.hex_a3.Thm_WeilConjectures_Homological_pullPlusShriekComp_commShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.lerayOpenRestrict_shiftCompat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (openShriekUnitNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

private theorem shd_ofCommShift_id (𝒞 : Type*) [Category* 𝒞] [HasShift 𝒞 ℤ] :
    ShiftStep.ofCommShift (𝟭 𝒞) = ShiftStep.id 𝒞 := by
  ext K
  rw [ShiftStep.ofCommShift_app, ShiftStep.id_app]
  simp [Functor.commShiftIso_id_hom_app]

/-- The open-proper restriction isomorphism is compatible with the shift step -/
theorem _root_.solution {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V)
    (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j] :
    ShiftStep.Compat
      (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP))))
        (rfShift (smallEtalePushforward g))) (ShiftStep.ofCommShift (pullPlus (restr jV))))
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward r)))
      (WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict jP r g jV H j).hom := by
  have := pullPlusShriekComp_commShift j jP
  have := openShriekAdjunction_commShift jP
  let σL := ShiftStep.ofCommShift (pullPlus (shriek j))
  let σM := ShiftStep.ofCommShift (pullPlus (shriek jP))
  let σR := ShiftStep.ofCommShift (pullPlus (restr jP))
  let σF := rfShift (smallEtalePushforward r)
  let σJ := ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP)))
  let σG := rfShift (smallEtalePushforward g)
  let σV := ShiftStep.ofCommShift (pullPlus (restr jV))
  have hd1 : ShiftStep.Compat σJ (σL.comp σM)
      (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom := by
    simp only [σJ, σL, σM]
    rw [← ShiftStep.ofCommShift_comp]
    exact ShiftStep.Compat.of_natTransCommShift _
  have hU : ShiftStep.Compat (ShiftStep.id _) (σM.comp σR) (openShriekUnitNatIso jP).hom := by
    simp only [σM, σR]
    rw [← shd_ofCommShift_id, ← ShiftStep.ofCommShift_comp]
    exact ShiftStep.Compat.of_natTransCommShift
      (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction jP).unit
  exact (ShiftStep.Compat.associator σJ σG σV).trans
    ((ShiftStep.Compat.whiskerLeft σJ (derivedPushOpenBaseChangeNatIso_shiftCompat jP r g jV H)).trans
    ((ShiftStep.Compat.whiskerRight (σR.comp σF) hd1).trans
    ((ShiftStep.Compat.associator σL σM (σR.comp σF)).trans
    (ShiftStep.Compat.whiskerLeft σL ((ShiftStep.Compat.symm (ShiftStep.Compat.associator σM σR σF)).trans
      ((ShiftStep.Compat.whiskerRight σF (ShiftStep.Compat.symm hU)).trans
        (ShiftStep.Compat.leftUnitor σF)))))))

end WeilConjectures.Homological
end

end
