-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_bot_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:54:31.649957+00:00
-- url     : https://prove2.me/submissions/7402073d-6fbc-4298-910d-4ad185d040fa

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution : dualOrder (⊥ : Subalgebra R (T → R)) = ⊤ := by
  refine eq_top_iff.2 fun g _ => Algebra.subset_adjoin ?_
  refine ⟨g 1 • (evalAt ⊥ 1).toLinearMap, fun χ h => ?_⟩
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h
  have : χ = 1 := MonoidHom.ext fun t => Units.ext (by
    have a := congrFun hr 1
    have b := congrFun hr t
    simp at a b
    simp [← b, a])
  subst this
  simp [evalAt]
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
