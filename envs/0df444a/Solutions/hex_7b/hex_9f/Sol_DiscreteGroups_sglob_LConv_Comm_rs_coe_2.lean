-- Prove2me | solution 2 for DiscreteGroups.sglob.LConv.Comm.rs_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:48.39862+00:00
-- url     : https://prove2.me/submissions/7dffe056-05a0-4d81-aea3-faa20eb0cf36

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution (W : Submodule ℂ V) (x : Module.End ℂ V) (h : ∀ v ∈ W, x v ∈ W) (v : W) :
    ((rs W x h v : W) : V) = x v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
