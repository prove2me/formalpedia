-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.resOrder_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:57:29.869577+00:00
-- url     : https://prove2.me/submissions/97656cba-10a2-4549-bc50-3b77600b0b46

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
import Theorems.hex_fe.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_mem_resOrder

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
theorem _root_.solution (ι : H →* T) (hι : Function.Injective ι) :
    resOrder ι (⊤ : Subalgebra R (T → R)) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  rw [mem_resOrder]
  exact ⟨Function.extend ι g 0, trivial, funext fun h => hι.extend_apply _ _ _⟩
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
