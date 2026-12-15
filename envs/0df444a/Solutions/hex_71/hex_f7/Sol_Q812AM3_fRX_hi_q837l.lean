-- Prove2me | solution 1 for Q812AM3.fRX_hi_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:03.176793+00:00
-- url     : https://prove2.me/submissions/b14c7087-66af-4e83-ae2f-b6165e5a0e32

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_91.hex_50.Thm_Q812AM3_fR_hi_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZW
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `x30` generic

`fRX`, `SlowKX`: `SlowK` with `x30` any value (after the initialization it is `memcpy`'s
leftover). `slowRX`: `slowR` (copied) for `fRX`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem fRX_hi_q837l_oai (u : State) (y B x0 : BitVec 64) :
    ∀ j : BitVec 5, 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → fRX u y B x0 j = u.regs.read j := by
  intro j h1 h2 h3
  unfold fRX upd; rw [if_neg h3]; exact fR_hi_q837l u B x0 j h1 h2 h3

end Q812AM3
end

theorem solution : type_of% @Q812AM3.fRX_hi_q837l_oai := @Q812AM3.fRX_hi_q837l_oai
