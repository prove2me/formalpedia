-- Prove2me | solution 1 for Q812AM3.ctxW_cases_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:29.703198+00:00
-- url     : https://prove2.me/submissions/2fd7aca6-a47a-48b1-b492-b1c03cd38863

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l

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

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem ctxW_cases_q837l_oai {a : BitVec 64} (h : CtxW a) : ∃ i, i < 8 ∧
    (a = mallocCtxAddr + 0x28#64 + BitVec.ofNat 64 i ∨ a = mallocCtxAddr + 0x30#64 + BitVec.ofNat 64 i ∨
      a = mallocCtxAddr + 0x48#64 + BitVec.ofNat 64 i) := by
  unfold CtxW InRange at h
  have e1 : (mallocCtxAddr + 0x28#64 : BitVec 64).toNat = 0x1011240 := rfl
  have e2 : (mallocCtxAddr + 0x48#64 : BitVec 64).toNat = 0x1011260 := rfl
  have e3 : (mallocCtxAddr + 0x30#64 : BitVec 64).toNat = 0x1011248 := rfl
  rw [e1, e2] at h
  have ha := a.isLt
  rcases h with h | h
  · by_cases h8 : a.toNat < 0x1011248
    · refine ⟨a.toNat - 0x1011240, by omega, Or.inl ?_⟩
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat_q837l _ _ (by rw [e1]; omega), e1]; omega
    · refine ⟨a.toNat - 0x1011248, by omega, Or.inr (Or.inl ?_)⟩
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat_q837l _ _ (by rw [e3]; omega), e3]; omega
  · refine ⟨a.toNat - 0x1011260, by omega, Or.inr (Or.inr ?_)⟩
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat_q837l _ _ (by rw [e2]; omega), e2]; omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctxW_cases_q837l_oai := @Q812AM3.ctxW_cases_q837l_oai
