-- Prove2me | solution 1 for ChachaPolyCt.Inst.imageLoaded_of_mem_eq
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:28:33.8465+00:00
-- url     : https://prove2.me/submissions/cdfc3a1b-6d02-4e77-a6b1-49497280a526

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

theorem imageLoaded_of_mem_eq_dev {s s' : State} (h : s'.mem = s.mem) (hl : ImageLoaded s) :
    ImageLoaded s' := by
  unfold ImageLoaded at *; rw [h]; exact hl

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s s' : State} (h : s'.mem = s.mem) (hl : ImageLoaded s) :
    ImageLoaded s' := by
  apply ChachaPolyCt.Inst.imageLoaded_of_mem_eq_dev <;> assumption

end
