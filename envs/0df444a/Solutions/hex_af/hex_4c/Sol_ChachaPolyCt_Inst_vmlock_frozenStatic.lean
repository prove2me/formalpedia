-- Prove2me | solution 1 for ChachaPolyCt.Inst.vmlock_frozenStatic
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:28:27.789798+00:00
-- url     : https://prove2.me/submissions/3f452554-344d-471b-83db-28b99be7d5f9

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

theorem vmlock_frozenStatic_dev {a : BitVec 64} (h : InVmlock a) : FrozenStatic a :=
  Or.inr (Or.inr (Or.inl h))

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {a : BitVec 64} (h : InVmlock a) : FrozenStatic a := by
  apply ChachaPolyCt.Inst.vmlock_frozenStatic_dev <;> assumption

end
