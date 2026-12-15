-- Prove2me | solution 1 for Q812L2.x_b_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:26.985732+00:00
-- url     : https://prove2.me/submissions/37a03cc9-7026-46ca-95eb-80537fdf24f7

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

section
-- module Solutions.Q837L.Q812.L2Mmap
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

/-! ## Instructions -/

theorem x_b_q837l_oai (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

/-! ## The kernel's non-fixed anonymous `mmap` -/

end Q812L2
end

theorem solution : type_of% @Q812L2.x_b_q837l_oai := @Q812L2.x_b_q837l_oai
