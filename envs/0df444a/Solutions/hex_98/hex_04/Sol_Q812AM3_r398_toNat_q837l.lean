-- Prove2me | solution 1 for Q812AM3.r398_toNat_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:42.302869+00:00
-- url     : https://prove2.me/submissions/97885dd3-6331-4c35-8189-67ed3e250f3b

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZH
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `mmap` branch from `0x100bc70`, generalized

`mTail`: from any state at `0x100bc70` whose memory differs from the entry's only in the
336-byte window and `ctx.brk` (set to `-1`), whose frame reads as after `pRun`, with `x20`,
`x24` and the callee-saved registers as at entry: `mRun`, then `slowTail` with `mArgs p.st x`.
Shared by the `ctx.brk = -1` path and the two `brk`-failure paths.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem r398_toNat_q837l_oai {a : BitVec 64} (h : R398 a) : 0x10115b0 ≤ a.toNat ∧ a.toNat < 0x10115b8 := by
  unfold R398 InRange at h
  have e : (mallocCtxAddr + 0x398#64 : BitVec 64).toNat = 0x10115b0 := rfl
  rw [e] at h; omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.r398_toNat_q837l_oai := @Q812AM3.r398_toNat_q837l_oai
