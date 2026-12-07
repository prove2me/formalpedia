-- Prove2me | solution 2 for TunnellMap.BlockGen.remainingTrace_initial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:19:32.63167+00:00
-- url     : https://prove2.me/submissions/4fbc7e27-9257-4c01-bc6c-0a0ad573d493

import Definitions.hex_20.hex_a3.Def_TunnellMap_OrderedGenerator
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_a1.hex_07.Def_TunnellMap_BlockGenerator
set_option autoImplicit true
open TunnellMap
open TunnellMap.BlockGen
open OrderedGenerator
variable {n : ℤ} {p : Triple}
theorem solution (s : BResidual n)
    (F : OrthogonalFrame (tau (residualSourceLift s))) :
    remainingTrace s F GenState.initial = fullTrace s F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
