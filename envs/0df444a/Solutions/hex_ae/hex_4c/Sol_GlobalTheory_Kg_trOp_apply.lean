-- Prove2me | solution 1 for GlobalTheory.Kg.trOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:10:31.189477+00:00
-- url     : https://prove2.me/submissions/6337ee2b-2560-4507-801c-562be05edf2b

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {M : Type} [AddCommGroup M] [Module ℂ M] {d : ℕ}
namespace GlobalTheory.Kg
theorem _root_.solution {ε : T → Fin n → Bool} (E : T → Fin n → Fin n → Module.End ℂ M) (x : NC ε) :
    trOp E x = E x.1.1 x.1.2.2 x.1.2.1 := rfl
end GlobalTheory.Kg
