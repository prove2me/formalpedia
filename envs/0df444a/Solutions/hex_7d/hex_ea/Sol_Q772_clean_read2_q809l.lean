-- Prove2me | solution 1 for Q772.clean_read2_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:17.275684+00:00
-- url     : https://prove2.me/submissions/917b8874-3ca7-4d3d-824e-cb39000bfd43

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

theorem clean_read2_q809l_oai (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772
end

theorem solution : type_of% @Q772.clean_read2_q809l_oai := @Q772.clean_read2_q809l_oai
