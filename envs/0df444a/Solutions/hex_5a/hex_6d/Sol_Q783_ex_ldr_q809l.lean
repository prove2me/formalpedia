-- Prove2me | solution 1 for Q783.ex_ldr_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:10.618605+00:00
-- url     : https://prove2.me/submissions/17914375-855c-4d86-bd9a-75a0ed0d0335

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

end Q772
end

section
-- module Solutions.Q809L.Q783.ChWrapSteps
/-!
# q783: instruction steps on explicit states `st (X b) R V M pc ps` against a stop `Fk`
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Execution of memory instructions on explicit states -/

theorem ex_ldr_q809l_oai (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64) (ps : PState)
    (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea : BitVec 64)
    (hd : (d == 31#5) = false) (hal : checkAddrSPAligned (st e R V M pc ps) addr = true)
    (hea : evalAddrMode (st e R V M pc ps) addr = (ea, none)) (hr : M.canRead ea sz.bytes = true) :
    execInstPure (.ldr w sz false (.gpr d) addr) (st e R V M pc ps)
      = st e (R.write d (ldVal w (M.readSized sz false ea))) V M (pc + 4#64) ps :=
  exec_ldr _ w sz d addr ea _ hd hal hea hr rfl

end Q783
end

theorem solution : type_of% @Q783.ex_ldr_q809l_oai := @Q783.ex_ldr_q809l_oai
