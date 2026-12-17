-- Prove2me | solution 1 for ChachaPolyCt.Inst.codeAt_wrote_offImage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:30.612665+00:00
-- url     : https://prove2.me/submissions/84a5663a-45ec-40b5-9880-c6930535147d

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

section
section
/-!
# Instance layer, part A: the loaded image, the shared environment, the static layout

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `ImageLoaded`, code at
`0x1001000`, `EnvOk`/`EnvKept`, the image's fixed static regions and the return-site table.
Lifted from q770 (Env), q772 (Common), q789 (Compose, SealErrBase), q793, q794 (Bridge) and
q812 (Wrap, Calloc4, ReallocC, Frame2, AllocMetaV3_A, Realloc3W).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Helpers -/

theorem h_toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## Layout facts -/

/-! ## Return sites -/

/-! ## Code and the loaded image -/

theorem codeAt_wrote_offImage_dev {A : BitVec 64 → Prop} {m m' : Memory}
    (hc : Arm64Ct.CodeAt m 0x1001000#64 scriptElfAt 0xe000) (w : Arm64Ct.Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Arm64Ct.CodeAt m' 0x1001000#64 scriptElfAt 0xe000 := by
  intro i hi
  obtain ⟨h1, h2⟩ := hc i hi
  refine ⟨(w.perm _).trans h1, (w.rd _ fun ha => hA _ ha ?_).trans h2⟩
  unfold InImage InRange
  rw [h_toNat_add_of _ i (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {A : BitVec 64 → Prop} {m m' : Memory}
    (hc : Arm64Ct.CodeAt m 0x1001000#64 scriptElfAt 0xe000) (w : Arm64Ct.Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Arm64Ct.CodeAt m' 0x1001000#64 scriptElfAt 0xe000 := by
  apply ChachaPolyCt.Inst.codeAt_wrote_offImage_dev <;> assumption

end
