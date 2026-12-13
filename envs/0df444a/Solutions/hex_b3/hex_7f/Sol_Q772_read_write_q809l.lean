-- Prove2me | solution 1 for Q772.read_write_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:36.935452+00:00
-- url     : https://prove2.me/submissions/56b30a98-096a-4076-a32a-68a9c067f2f7

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q772.Leaf
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

theorem read_write_q809l_oai (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

end Q772
end

theorem solution : type_of% @Q772.read_write_q809l_oai := @Q772.read_write_q809l_oai
