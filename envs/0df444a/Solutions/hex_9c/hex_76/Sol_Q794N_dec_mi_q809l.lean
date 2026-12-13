-- Prove2me | solution 1 for Q794N.dec_mi_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:47.232321+00:00
-- url     : https://prove2.me/submissions/417fe612-549e-45be-9696-721323a63e7a

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.Head256
/-!
# q794n: the 256-byte loop from its head `0x10093c0` to the branch `0x10097e0`

The setup of the scalar block and the three NEON blocks, the ten double rounds, the final additions.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem dec_mi_q809l_oai (o : Nat) (l : List MI)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun x => some x.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

end Q794N
end

theorem solution : type_of% @Q794N.dec_mi_q809l_oai := @Q794N.dec_mi_q809l_oai
