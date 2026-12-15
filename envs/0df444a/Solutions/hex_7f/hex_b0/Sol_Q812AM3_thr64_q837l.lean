-- Prove2me | solution 1 for Q812AM3.thr64_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:34:17.15433+00:00
-- url     : https://prove2.me/submissions/7f7ff87f-b17b-445f-8784-11d296870d13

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
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l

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
-- module Solutions.Q837L.Q812.AllocMetaV3_W
/-!
# q812 `__malloc_alloc_meta` (Brief R): `QA` from the slow path's tail

`TailH`: what a path of the slow path (new page `a.P`) leaves at `0x100bdcc` (memory `Mt`, OS
state `O`): the frame, the context's words, the new page read-write and in the new mappings `NR`,
the bytes and permissions kept off `NR` (bytes also off the stack window and the context's mutable
words), and the region facts of `npSt p.st a`. `slowTail`: then the run from `0x100bdcc` ends in
`QA` (tails `tailA`, `tailB`; final state `slowFin` with `npBody` and `carveBody`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem thr64_q837l_oai {A : BitVec 64 → Prop} {m m' : Memory} {x v : BitVec 64} (W : Q772.Wrote A m m')
    (h : ∀ i, i < 8 → ¬ A (x + BitVec.ofNat 64 i)) (hb : U64At m x v) : U64At m' x v :=
  bytesAt_wrote W (fun i hi => h i (by rw [len_leBytes64_q837l] at hi; exact hi)) hb

end Q812AM3
end

theorem solution : type_of% @Q812AM3.thr64_q837l_oai := @Q812AM3.thr64_q837l_oai
