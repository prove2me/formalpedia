-- Prove2me | solution 1 for Q812AM3.rM1_wrote_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:46.526713+00:00
-- url     : https://prove2.me/submissions/54d3cae5-301f-4d07-8e71-7951fb2826ed

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZA
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `avail_meta_areas` branch

`isRw_of_lazy`, `bytes_tr` (bytes kept through equal permissions, metadata and contents),
`pg_bytes` (the page-size word `libc.page_size = 4096` from `readLe`), `rM1_rd` and `rM1_wrote`
(the two pair stores of `x21`–`x24`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem rM1_wrote_q837l_oai {m : Memory} {v : BitVec 5 → BitVec 64} {B : BitVec 64}
    (hBo : B.toNat + 0x50 < 2 ^ 64)
    (hfr : ∀ o, o + 8 ≤ 0x50 → Q772.RwN m (B + BitVec.ofNat 64 o) 8) :
    Q772.Wrote (InRange B 0x50) m (rM1 m v B) := by
  have e28 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  have e38 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 0x38 := by rw [BitVec.add_assoc]; rfl
  have inB : ∀ o, o + 8 ≤ 0x50 → Q772.InSet (InRange B 0x50) (B + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by
      unfold InRange
      rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  unfold rM1
  refine (((Q772.Wrote.w64_q837l _ (inB 0x20 (by omega)) (hfr 0x20 (by omega))).trans_q837l
    (Q772.Wrote.w64_q837l _ ?_ (Q772.rwN_write64_q837l _ _ ?_))).trans_q837l
    (Q772.Wrote.w64_q837l _ (inB 0x30 (by omega)) (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
      (hfr 0x30 (by omega)))))).trans_q837l
    (Q772.Wrote.w64_q837l _ ?_ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_))))
  · rw [e28]; exact inB 0x28 (by omega)
  · rw [e28]; exact hfr 0x28 (by omega)
  · rw [e38]; exact inB 0x38 (by omega)
  · rw [e38]; exact hfr 0x38 (by omega)

end Q812AM3
end

theorem solution : type_of% @Q812AM3.rM1_wrote_q837l_oai := @Q812AM3.rM1_wrote_q837l_oai
