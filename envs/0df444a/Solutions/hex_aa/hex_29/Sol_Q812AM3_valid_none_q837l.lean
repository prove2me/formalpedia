-- Prove2me | solution 1 for Q812AM3.valid_none_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:16.959082+00:00
-- url     : https://prove2.me/submissions/a2610255-42ef-48fa-9f77-aeb6d7e75457

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.L2Mmap
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

/-! ## Instructions -/

/-! ## The kernel's non-fixed anonymous `mmap` -/

theorem ofNat_succ_add (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem allPerm_at {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, m.allPerm p a n = true → ∀ i, i < n →
      p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, a, h, i, hi => by
    unfold Mem.allPerm at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]; exact h.1
    | succ j =>
      rw [← ofNat_succ_add]
      exact allPerm_at h.2 j (by omega)

theorem add_ofNat_sub (a base : BitVec 64) : base + BitVec.ofNat 64 (a - base).toNat = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := base.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

/-- A byte mapped before a valid placement is outside it. -/
theorem mapped_not_in {m : Memory} {base a : BitVec 64} {size : Nat} (hv : ValidMmapAddr m base size)
    (ha : (m.perm a).mapped = true) : ¬ (a - base).toNat < size := by
  intro hlt
  have h := allPerm_at hv.2.2.2.2.2 _ hlt
  rw [add_ofNat_sub] at h
  rw [ha] at h
  cases h

end Q812L2
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZD
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch, `0x100bc70` to `0x100bdcc`

`mRun`: `mmap(0, 4096 << (shift + 1), PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` through the
wrapper (`mmapRunI`), the failure check (not taken), `ctx.avail_meta_area_count = (2 << shift) - 1`,
`ctx.meta_alloc_shift = shift + 1`, `ctx.avail_meta_areas = x + 4096`, then `mpTail` (the
`mprotect` of the page `x + 4096`).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds Mem.readSized

/-! ## Memory of the mapping -/

theorem valid_none_q837l_oai {m : Memory} {x a : BitVec 64} {n : Nat} (hv : ValidMmapAddr m x n)
    (h : (a - x).toNat < n) : m.perm a = none := by
  cases hp : m.perm a with
  | none => rfl
  | some q => exact absurd h (mapped_not_in hv (by rw [hp]; rfl))

end Q812AM3
end

theorem solution : type_of% @Q812AM3.valid_none_q837l_oai := @Q812AM3.valid_none_q837l_oai
