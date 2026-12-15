-- Prove2me | solution 1 for Q812AM3.unf_perm_in_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:14.550964+00:00
-- url     : https://prove2.me/submissions/bec78490-1aca-4eda-9fd2-d01c50ddf215

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZN
/-!
# q812 `__malloc_alloc_meta` (Brief R): musl's `mmap` with `MAP_FIXED`

`mmapFxRun`: musl's `mmap` (`0x100d114`) with `flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`,
`prot = PROT_NONE` and `len = 4096` at a page-aligned `A` without frozen bytes: the fixed branch
(`tbnz w19, #4` taken) saves `x1`, `x5`, calls `__vm_wait` (with `vmlock` zero), reloads them and
joins the common path; the kernel's deterministic `MAP_FIXED` result is `A`. The memory after the
call is `mzM (unmapNonFrozen A 4096) A 4096` with the 96 bytes below the entry stack pointer
written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem unf_perm_in_q837l_oai {m : Memory} {A a : BitVec 64} {L : Nat} (hi : (a - A).toNat < L)
    (hf : (m.perm a).frozen = false) : (m.unmapNonFrozen A L).perm a = none := by
  have e : (m.unmapNonFrozen A L).cells a = none := by
    unfold Mem.unmapNonFrozen; dsimp only
    rw [if_pos (by rw [Bool.and_eq_true, decide_eq_true_iff, hf]; exact ⟨hi, rfl⟩)]
  unfold Mem.perm; rw [e]

end Q812AM3
end

theorem solution : type_of% @Q812AM3.unf_perm_in_q837l_oai := @Q812AM3.unf_perm_in_q837l_oai
