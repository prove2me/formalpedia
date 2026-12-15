-- Prove2me | solution 1 for Q812AM3.pg_bytes_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:31:00.714525+00:00
-- url     : https://prove2.me/submissions/8e44ee32-f88c-41ec-ace6-94850680da8e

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

theorem pg_bytes_q837l_oai {m : Memory} (h : readLe m (libcAddr + 48#64) 8 = 4096)
    (hr : ∀ i, i < 8 → IsRw m (0x1010fa8#64 + BitVec.ofNat 64 i)) :
    U64At m 0x1010fa8#64 4096#64 := by
  simp only [readLe, libcAddr, BitVec.reduceAdd, Nat.mul_zero, Nat.add_zero] at h
  have b0 := (m.read8 0x1010fa8#64).isLt
  have b1 := (m.read8 0x1010fa9#64).isLt
  have b2 := (m.read8 0x1010faa#64).isLt
  have b3 := (m.read8 0x1010fab#64).isLt
  have b4 := (m.read8 0x1010fac#64).isLt
  have b5 := (m.read8 0x1010fad#64).isLt
  have b6 := (m.read8 0x1010fae#64).isLt
  have b7 := (m.read8 0x1010faf#64).isLt
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨hr i hi8, ?_⟩
  have e : ∀ j, j < 8 → (0x1010fa8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x1010fa8 + j) :=
    fun j hj => by apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [e i hi8]
  apply BitVec.eq_of_toNat_eq
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp [leBytes64]
  all_goals omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.pg_bytes_q837l_oai := @Q812AM3.pg_bytes_q837l_oai
