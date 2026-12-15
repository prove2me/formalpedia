-- Prove2me | solution 1 for Q812AM3.countPerm_all_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:42.996136+00:00
-- url     : https://prove2.me/submissions/aa17194a-947b-4f21-be8b-8ea881a63f6f

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZP
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first `brk` area's tail

`b1Ok`: at `0x100bd28` after the first area's `brk(B0 + 8192)` and the `MAP_FIXED` `PROT_NONE`
guard page `[B0, B0 + 4096)` (`B0 = alB brkStart`): `ctx.avail_meta_area_count := 1`,
`ctx.brk := B0 + 8192`, `b 0x100bdcc`, then `slowTail` with the new page `B0 + 4096` (`b1Args`),
the reservations unchanged and `NR = [B0, B0 + 8192)`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds Mem.readSized

theorem countPerm_all_q837l_oai {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → m.perm (a + BitVec.ofNat 64 i) = some Perm.rw) →
    m.countPerm (· == some Perm.rw) a n = n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 : m.perm a = some Perm.rw := by simpa using h 0 (by omega)
    have ih := countPerm_all_q837l_oai n (a + 1#64) (fun i hi => by
      rw [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]
      exact h (i + 1) (by omega))
    have e : (some Perm.rw == some Perm.rw) = true := rfl
    simp only [Mem.countPerm, h0, ih, e, if_true]
    omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.countPerm_all_q837l_oai := @Q812AM3.countPerm_all_q837l_oai
