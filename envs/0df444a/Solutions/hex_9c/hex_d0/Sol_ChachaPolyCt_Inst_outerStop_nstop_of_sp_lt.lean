-- Prove2me | solution 1 for ChachaPolyCt.Inst.outerStop_nstop_of_sp_lt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:12.625655+00:00
-- url     : https://prove2.me/submissions/f1db1c68-284f-42c1-b5fb-5f2a4b7c7c6f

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

theorem outerStop_nstop_of_sp_lt_dev {Outer : BitVec 64 → Prop} {s : State} {sp : BitVec 64}
    (h : sp.toNat < s.sp.toNat) : Arm64Ct.OuterStop Outer (Arm64Ct.NStop Outer s) sp := by
  intro u hu hr
  rcases hu with ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h' | h')
  · right; rw [h1]; exact h
  · rw [hr] at h1; cases h1
  · rw [hr] at h1; cases h1
  · right; omega
  · left; exact h'

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {Outer : BitVec 64 → Prop} {s : State} {sp : BitVec 64}
    (h : sp.toNat < s.sp.toNat) : Arm64Ct.OuterStop Outer (Arm64Ct.NStop Outer s) sp := by
  apply ChachaPolyCt.Inst.outerStop_nstop_of_sp_lt_dev <;> assumption

end
