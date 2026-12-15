-- Prove2me | solution 1 for Q812AM3.r398_set_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:41.100549+00:00
-- url     : https://prove2.me/submissions/6d6d607e-06cd-453f-b4d7-61cd0288b05f

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_b4.hex_19.Thm_Q812AM3_ctxB_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZK
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `ctx.brk = C ∉ {0, -1}`

`slowB2`: from `0x100bc10` with `avail_meta_areas = 0` and `ctx.brk = C ∉ {0, -1}`: `pRun`, then
`b2Run`; a failed `brk` goes on through `mTail` (the `mmap` branch); a successful `brk` is handed to
`HOK` (the tail from `0x100bd28`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem r398_set_q837l_oai : Q772.InSet R398 (mallocCtxAddr + 0x398#64) 8 := fun i hi => by
  show InRange (mallocCtxAddr + 0x398#64) 8 (mallocCtxAddr + BitVec.ofNat 64 0x398 + BitVec.ofNat 64 i)
  unfold InRange; rw [ctxB_q837l 0x398 i (by omega)]
  have e : (mallocCtxAddr + 0x398#64 : BitVec 64).toNat = 0x10115b0 := rfl
  rw [e]; omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.r398_set_q837l_oai := @Q812AM3.r398_set_q837l_oai
