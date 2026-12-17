-- Prove2me | solution 1 for ChachaPolyCt.Inst.envOk_of_isRw
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:41.530682+00:00
-- url     : https://prove2.me/submissions/01916b04-7a40-4422-8ca1-b6f37ac9dc5e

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

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

theorem envOk_of_isRw_dev {s s' : State} (h : EnvOk s) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hrw : ∀ a, InWritableImage a → IsRw s.mem a → IsRw s'.mem a)
    (hvm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' :=
  ⟨htp.trans h.1, fun a ha => hrw a ha (h.2.1 a ha), fun a ha => (hvm a ha).trans (h.2.2 a ha)⟩

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s s' : State} (h : EnvOk s) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hrw : ∀ a, InWritableImage a → IsRw s.mem a → IsRw s'.mem a)
    (hvm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' := by
  apply ChachaPolyCt.Inst.envOk_of_isRw_dev <;> assumption

end
