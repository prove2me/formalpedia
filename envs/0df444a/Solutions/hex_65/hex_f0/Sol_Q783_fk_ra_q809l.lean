-- Prove2me | solution 1 for Q783.fk_ra_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:14.19602+00:00
-- url     : https://prove2.me/submissions/0ad7639f-f534-422a-9b44-59ebead6087f

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_b3.hex_7f.Thm_Q772_read_write_q809l

section
-- module Solutions.Q809L.Q783.ChWrapExec
/-!
# q783: lockstep execution across calls (two traces related by `ctTraceEquiv`)

`Reach2 k s₀ S Q`: as q772's `Reach`, but the two runs may have different traces, related by
`ctTraceEquiv`. A segment of code inside the caller's frame is executed with q772's `Reach`
against a *fake* stop state `fk S tpc` (the start state with `x30 := tpc`), which stops at the
segment's end `tpc` (`Reach2.seg`); a callee is crossed with its `CtCallOut` (`Reach2.call`).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {s₀ S T : Bool → State} {Q : (Bool → State) → Prop}

theorem fk_ra_q809l_oai (S : Bool → State) (tpc : BitVec 64) (b : Bool) : (fk S tpc b).regs.read 30 = tpc := by
  simp only [fk, read_write_q809l, if_true]

end Q783
end

theorem solution : type_of% @Q783.fk_ra_q809l_oai := @Q783.fk_ra_q809l_oai
