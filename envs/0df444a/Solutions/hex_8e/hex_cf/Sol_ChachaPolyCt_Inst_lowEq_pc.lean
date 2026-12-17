-- Prove2me | solution 1 for ChachaPolyCt.Inst.lowEq_pc
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:27.257648+00:00
-- url     : https://prove2.me/submissions/503ae27d-0fb9-4d08-8b4f-7e466dd61a31

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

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

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

/-! ## Low equivalence -/

theorem lowEq_pc_dev {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (x : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with pc := x } { s₂ with pc := x } := by
  obtain ⟨a, b, c, d, e, f, g, hsp, _, rest⟩ := h
  exact ⟨a, b, c, d, e, f, g, hsp, rfl, rest⟩

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (x : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with pc := x } { s₂ with pc := x } := by
  apply ChachaPolyCt.Inst.lowEq_pc_dev <;> assumption

end
