-- Prove2me | solution 1 for ChachaPolyCt.Inst.not_nstop_of_ra
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:08.64477+00:00
-- url     : https://prove2.me/submissions/5ebcc864-22e6-4906-a4b3-7a69b3beb9fb

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
section
section
/-!
# Instance layer, part B: stops, steps and calls of the two runs; low equivalence

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about the nested stop
`NStop`, one lockstep step of the executable's code, tail calls, monotonicity of `CtCall`, leaf
contracts from lockstep runs, and low equivalence after register and memory updates. Lifted from
q812 (Wrap, Calloc1, Realloc3S, ReallocG, AllocMetaV3_ZZG, Weak, ImplW, ReallocF, ReallocN) and
q794 (Bridge).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Not a stop -/

theorem not_nstop_of_ra_dev {Outer : BitVec 64 → Prop} {t u : State} {c : Nat}
    (hrun : u.status = .Running) (hra : (t.regs.read 30).toNat < c) (hpc : c ≤ u.pc.toNat)
    (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ Outer u.pc) : ¬ Arm64Ct.NStop Outer t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hpc; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · exact hm h

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {Outer : BitVec 64 → Prop} {t u : State} {c : Nat}
    (hrun : u.status = .Running) (hra : (t.regs.read 30).toNat < c) (hpc : c ≤ u.pc.toNat)
    (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ Outer u.pc) : ¬ Arm64Ct.NStop Outer t u := by
  apply ChachaPolyCt.Inst.not_nstop_of_ra_dev <;> assumption

end
