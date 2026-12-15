-- Prove2me | solution 1 for Q812AM3.isRw_of_lazy_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:54.958693+00:00
-- url     : https://prove2.me/submissions/f2aa1f96-2838-4eda-b95b-803831cec9a3

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZA
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `avail_meta_areas` branch

`isRw_of_lazy`, `bytes_tr` (bytes kept through equal permissions, metadata and contents),
`pg_bytes` (the page-size word `libc.page_size = 4096` from `readLe`), `rM1_rd` and `rM1_wrote`
(the two pair stores of `x21`–`x24`).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem isRw_of_lazy_q837l_oai {m : Memory} {a : BitVec 64} (hp : m.perm a = some Perm.rw)
    (hl : m.isLazyFree a = false) : IsRw m a := by
  refine ⟨hp, ?_⟩
  unfold Mem.metaReadable
  unfold Mem.isLazyFree at hl
  rcases hc : m.cells a with _ | ⟨_ | ⟨pp, v⟩, x⟩
  · rfl
  · rfl
  · rw [hc] at hl; simpa [VmMeta.readable] using hl

end Q812AM3
end

theorem solution : type_of% @Q812AM3.isRw_of_lazy_q837l_oai := @Q812AM3.isRw_of_lazy_q837l_oai
