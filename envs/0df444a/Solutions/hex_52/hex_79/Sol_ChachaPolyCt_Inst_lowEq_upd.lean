-- Prove2me | solution 1 for ChachaPolyCt.Inst.lowEq_upd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:28.177554+00:00
-- url     : https://prove2.me/submissions/e217e736-b67f-40ba-90f2-2a9c195df557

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

theorem lowEq_upd_dev {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (r₁ r₂ : RegFile)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i) (sp pc : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with regs := r₁, sp := sp, pc := pc }
      { s₂ with regs := r₂, sp := sp, pc := pc } := by
  obtain ⟨-, a1, a2, a3, a4, a5, a6, -, -, a9⟩ := h
  exact ⟨hr, a1, a2, a3, a4, a5, a6, rfl, rfl, a9⟩

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (r₁ r₂ : RegFile)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i) (sp pc : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with regs := r₁, sp := sp, pc := pc }
      { s₂ with regs := r₂, sp := sp, pc := pc } := by
  apply ChachaPolyCt.Inst.lowEq_upd_dev <;> assumption

end
