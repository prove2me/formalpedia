-- Prove2me | solution 1 for Q772.al_gpr_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:04.335537+00:00
-- url     : https://prove2.me/submissions/77a25318-76eb-4cd8-a7a3-4c5bd7d42e79

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q772.StrBase
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

/-! ## Loads and stores -/

theorem al_gpr_q809l_oai (s : State) (addr : AddrMode) (h : ∃ n, addr.baseReg = .gpr n) :
    checkAddrSPAligned s addr = true := by
  obtain ⟨n, h⟩ := h
  unfold checkAddrSPAligned checkRegSPAligned
  rw [h]

/-! ## Address modes -/

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

/-! ## Memory written -/

end Q772
end

theorem solution : type_of% @Q772.al_gpr_q809l_oai := @Q772.al_gpr_q809l_oai
