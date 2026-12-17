-- Prove2me | solution 1 for ChachaPolyCt.Inst.clean_svcObs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:28:40.835822+00:00
-- url     : https://prove2.me/submissions/24096c86-d67c-471f-bf45-4efc3aca437f

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
section
section
/-!
# Instance layer, part K: system calls under a deterministic kernel

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `svc #0`: its effects,
the kernel's result under `KernelOk` for `brk`, `munmap`, `mprotect`, `mmap`, `mremap`, normal
returns, the cross-run agreement of the non-placing calls, and one `svc #0` in lockstep. Lifted
from q812 (Svc, L2Kern).
-/

open Arm64 Arm64Ct

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## The `svc` instruction and its effects -/

theorem clean_svcObs_dev (nr : BitVec 64) (l : List (BitVec 64)) :
    Arm64Ct.Clean [.svcObs nr l] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution (nr : BitVec 64) (l : List (BitVec 64)) :
    Arm64Ct.Clean [.svcObs nr l] := by
  apply ChachaPolyCt.Inst.clean_svcObs_dev <;> assumption

end
