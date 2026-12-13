-- Prove2me | solution 1 for Q772.Reach.done_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:31.079756+00:00
-- url     : https://prove2.me/submissions/9649bf14-bd9d-4139-aefb-180a39154e63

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

theorem Reach.done_q809l_oai (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨[], S, fun b => ⟨.here (hs b), .here (Or.inl (hs b))⟩,
    fun _ h => (List.not_mem_nil h).elim, h⟩

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772
end

theorem solution : type_of% @Q772.Reach.done_q809l_oai := @Q772.Reach.done_q809l_oai
