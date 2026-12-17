-- Prove2me | solution 1 for ChachaPolyCt.Inst.envKept_of_stackWrite
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:02.668493+00:00
-- url     : https://prove2.me/submissions/a1575f22-ba2c-42a7-b7e0-361d25274473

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

/-! ## Layout facts -/

theorem frozenStatic_image_dev {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr,
    gotLen, libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

theorem envKept_of_stackWrite_dev {s U : State} {lo : BitVec 64} (r : RegFile) (m : Memory)
    (x : BitVec 64) (w : Arm64Ct.Wrote (stackBelow lo s.sp) s.mem m)
    (hni : ∀ a, stackBelow lo s.sp a → ¬ InImage a)
    (h : EnvKept { s with regs := r, mem := m, pc := x } U) : EnvKept s U := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨p1, v1⟩ := h2 a ha
    exact ⟨p1.trans (w.perm a), v1.trans (w.vm a)⟩
  · exact (h3 a ha).trans (w.rd a (fun hb => hni a hb (frozenStatic_image_dev ha)))

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s U : State} {lo : BitVec 64} (r : RegFile) (m : Memory)
    (x : BitVec 64) (w : Arm64Ct.Wrote (stackBelow lo s.sp) s.mem m)
    (hni : ∀ a, stackBelow lo s.sp a → ¬ InImage a)
    (h : EnvKept { s with regs := r, mem := m, pc := x } U) : EnvKept s U := by
  apply ChachaPolyCt.Inst.envKept_of_stackWrite_dev <;> assumption

end
