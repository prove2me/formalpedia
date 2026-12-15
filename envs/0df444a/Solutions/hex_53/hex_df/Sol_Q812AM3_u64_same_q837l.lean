-- Prove2me | solution 1 for Q812AM3.u64_same_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:12.51247+00:00
-- url     : https://prove2.me/submissions/a80d1d4e-31de-4bae-bb8e-bea69fb78e19

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch's `TailH`

`bytes_tr'` (bytes kept with permissions and metadata kept on the read-write bytes),
`u64_same`, `ctxW_cases`, `inR_sub` / `sub_inR` (ranges against `(a - x).toNat`), `getElem_snoc`,
`mArgs` (the new page and reservation of the branch).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem u64_same_q837l_oai {m1 m2 : Memory} {a w : BitVec 64} (h1 : U64At m1 a w) (h2 : U64At m2 a w)
    {i : Nat} (hi : i < 8) : m1.read8 (a + BitVec.ofNat 64 i) = m2.read8 (a + BitVec.ofNat 64 i) :=
  (h1 i (by rw [len_leBytes64_q837l]; exact hi)).2.trans (h2 i (by rw [len_leBytes64_q837l]; exact hi)).2.symm

end Q812AM3
end

theorem solution : type_of% @Q812AM3.u64_same_q837l_oai := @Q812AM3.u64_same_q837l_oai
