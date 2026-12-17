-- Prove2me | solution 1 for ChachaPolyCt.Inst.linuxSvcEffects_regOnly
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:41.344207+00:00
-- url     : https://prove2.me/submissions/ef64f15e-ad57-42b6-b87e-62795f0aa0f4

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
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

theorem linuxSvcEffects_regOnly_dev (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr)
    (ho : RegOnly nr) (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem solution (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr)
    (ho : RegOnly nr) (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (svcArgs s s' nr)] := by
  apply ChachaPolyCt.Inst.linuxSvcEffects_regOnly_dev <;> assumption

end
