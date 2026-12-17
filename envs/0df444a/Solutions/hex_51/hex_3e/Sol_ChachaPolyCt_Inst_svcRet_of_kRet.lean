-- Prove2me | solution 1 for ChachaPolyCt.Inst.svcRet_of_kRet
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:08.338982+00:00
-- url     : https://prove2.me/submissions/a5b742b0-b150-4000-9cf1-23a7c0024356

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

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

theorem h_rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

theorem svcRet_of_kRet_dev {s r : State} (h : KRet s r) : SvcRet s (wrapSvcState s r) := by
  obtain ⟨m, o, x, rfl⟩ := h
  refine ⟨rfl, rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (s.regs.write 0#5 x).read i = s.regs.read i
  rw [h_rd_wr, if_neg hi]

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem solution {s r : State} (h : KRet s r) : SvcRet s (wrapSvcState s r) := by
  apply ChachaPolyCt.Inst.svcRet_of_kRet_dev <;> assumption

end
