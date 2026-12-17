-- Prove2me | solution 1 for ChachaPolyCt.Inst.k_mmap
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:52.638659+00:00
-- url     : https://prove2.me/submissions/d8a5d314-5517-4ea1-a182-2fbd7529f71b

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

/-! ## The kernel's result at each call -/

theorem k_mmap_dev {k : State → State} (hk : Arm64Ct.KernelOk k) (s : State)
    (h8 : s.regs.read 8 = 222#64) : execMmapRel s (k s) := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 222#64 from h8, show Syscall.standardTable.find? (·.1 == 222#64) =
    some (222#64, execMmapRel) from rfl] at hs
  exact hs

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {k : State → State} (hk : Arm64Ct.KernelOk k) (s : State)
    (h8 : s.regs.read 8 = 222#64) : execMmapRel s (k s) := by
  apply ChachaPolyCt.Inst.k_mmap_dev <;> assumption

end
