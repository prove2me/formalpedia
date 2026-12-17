-- Prove2me | solution 1 for ChachaPolyCt.Inst.envKept_of_mem_eq
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:58.177941+00:00
-- url     : https://prove2.me/submissions/5bd02458-1483-46fb-9623-1a42d3c9b1ee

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

theorem envKept_of_mem_eq_dev {s₀ s s' : State} (hm : s'.mem = s.mem)
    (ht : s'.tpidrEl0 = s.tpidrEl0) (h : EnvKept s₀ s) : EnvKept s₀ s' := by
  unfold EnvKept at *; rw [hm, ht]; exact h

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s₀ s s' : State} (hm : s'.mem = s.mem)
    (ht : s'.tpidrEl0 = s.tpidrEl0) (h : EnvKept s₀ s) : EnvKept s₀ s' := by
  apply ChachaPolyCt.Inst.envKept_of_mem_eq_dev <;> assumption

end
