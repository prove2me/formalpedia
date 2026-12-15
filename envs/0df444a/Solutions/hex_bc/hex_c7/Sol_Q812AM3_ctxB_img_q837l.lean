-- Prove2me | solution 1 for Q812AM3.ctxB_img_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:45.174505+00:00
-- url     : https://prove2.me/submissions/a3a34a74-59ac-4bc8-b664-1ba5042884b1

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Theorems.hex_7d.hex_5b.Thm_Q812AM3_ctx_image_q837l
import Theorems.hex_9b.hex_6e.Thm_Q812AM3_ctx_word_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_T
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's tail, `0x100bdcc`–`0x100bdb4`

`tailA`: `0x100bdcc`–`0x100bdec`: `ctx.avail_meta_area = P + 4096`, `ctx.avail_meta_areas -= 1`,
the old tail's `next` (or `ctx.meta_area_head`) set to `P = x21`. `tailB`: `0x100bdf0`–`0x100be20`:
`ctx.meta_area_tail = P`, the new page's `check` and `nslots`, `x19 = P + 24`, the restores of
`x21`–`x24`, then the carve's tail (`tailRun`) and the return (`retRun`).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds Mem.readSized

theorem ctxB_img_q837l_oai (c i : Nat) (h : c + i < 0x3a0) :
    InImage (mallocCtxAddr + BitVec.ofNat 64 c + BitVec.ofNat 64 i) :=
  ctx_image_q837l (ctx_word_q837l c i h)

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctxB_img_q837l_oai := @Q812AM3.ctxB_img_q837l_oai
