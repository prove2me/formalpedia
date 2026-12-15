-- Prove2me | solution 1 for Q812AM3.rM1_u64_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:45.228865+00:00
-- url     : https://prove2.me/submissions/9e2cefcb-1580-4caa-925f-451aca13b5f4

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_43.hex_3f.Thm_Q812AM3_inRange_add_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw_q837l (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_H
/-!
# q812 `__malloc_alloc_meta` (Brief R): the return, `0x100bda4`–`0x100bdb4`, and the stop of a
path without system calls

* `retRun`: `stp xzr, xzr, [x19]; mov x0, x19; ldp x19, x20, [sp, #0x10];
  ldp x29, x30, [sp], #0x50; ret`;
* `finNS`: `QA` at the return of a path that only wrote the frame and bytes `HW` of the
  allocator's footprint, with no system call.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Memory helpers -/

/-- A word kept by a write of a word apart from it. -/
theorem u64_wa {m : Memory} {a x v : BitVec 64} (w : BitVec 64) (ha : Q772.RwN m a 8)
    (hof : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ i, i < 8 → ¬ InRange a 8 (x + BitVec.ofNat 64 i))
    (h : U64At m x v) : U64At (m.write64 a w) x v :=
  bytesAt_wrote (Q772.Wrote.w64_q837l (A := InRange a 8) w (fun i hi => inRange_add_q837l hof hi) ha)
    (fun i hi => hd i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

/-! ## The return -/

/-! ## The stop of a path without system calls -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZE
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's prefix with `avail_meta_areas = 0`

`rM1_u64`: the pair stores keep the image words. `pRun`: `0x100bc10` to `0x100bc34` when
`ctx.avail_meta_area_count = 0` (`cbnz x2` not taken). `mDirect`: `0x100bc34` with
`ctx.brk = -1` (`ldr x21`, `cmn x21, #1`, `b.eq`) to `0x100bc70`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem rM1_u64_q837l_oai {m : Memory} {v : BitVec 5 → BitVec 64} {B : BitVec 64}
    (hBo : B.toNat + 0x50 ≤ 2 ^ 64)
    (hfr : ∀ o, o + 8 ≤ 0x50 → Q772.RwN m (B + BitVec.ofNat 64 o) 8)
    (hfi : ∀ y, InRange B 0x50 y → ¬ InImage y) {x y : BitVec 64}
    (hx : ∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) (h : U64At m x y) :
    U64At (rM1 m v B) x y := by
  have hBn : ∀ o, o < 0x50 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun o ho =>
    toNat_add_ofNat_q837l _ _ (by omega)
  have e28 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  have e38 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 0x38 := by rw [BitVec.add_assoc]; rfl
  have offF : ∀ (o : Nat), o + 8 ≤ 0x50 →
      ∀ i, i < 8 → ¬ InRange (B + BitVec.ofNat 64 o) 8 (x + BitVec.ofNat 64 i) :=
    fun o ho i hi hr => hfi _ (by
      unfold InRange at hr ⊢; rw [hBn o (by omega)] at hr; omega) (hx i hi)
  unfold rM1
  refine u64_wa _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_)))
    ?_ ?_ (u64_wa _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_)) ?_ ?_
      (u64_wa _ (Q772.rwN_write64_q837l _ _ ?_) ?_ ?_ (u64_wa _ ?_ ?_ ?_ h)))
  · rw [e38]; exact hfr 0x38 (by omega)
  · rw [e38, hBn 0x38 (by omega)]; omega
  · rw [e38]; exact offF 0x38 (by omega)
  · exact hfr 0x30 (by omega)
  · rw [hBn 0x30 (by omega)]; omega
  · exact offF 0x30 (by omega)
  · rw [e28]; exact hfr 0x28 (by omega)
  · rw [e28, hBn 0x28 (by omega)]; omega
  · rw [e28]; exact offF 0x28 (by omega)
  · exact hfr 0x20 (by omega)
  · rw [hBn 0x20 (by omega)]; omega
  · exact offF 0x20 (by omega)

end Q812AM3
end

theorem solution : type_of% @Q812AM3.rM1_u64_q837l_oai := @Q812AM3.rM1_u64_q837l_oai
