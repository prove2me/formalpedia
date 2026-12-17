-- Prove2me | solution 1 for ChachaPolyCt.Inst.argEq_of_placementView
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:28:42.40101+00:00
-- url     : https://prove2.me/submissions/94ede93f-a78b-49aa-88ad-c91191bd9082

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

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

theorem argEq_of_placementView_dev {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) :
    ArgEq s₁ s₂ := h.1

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem solution {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) :
    ArgEq s₁ s₂ := by
  apply ChachaPolyCt.Inst.argEq_of_placementView_dev <;> assumption

end
