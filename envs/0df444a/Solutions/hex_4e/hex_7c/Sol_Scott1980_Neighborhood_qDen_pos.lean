-- Prove2me | solution 1 for Scott1980.Neighborhood.qDen_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:09:37.482115+00:00
-- url     : https://prove2.me/submissions/40fc0eae-73f0-4619-a57f-ff73e46f5bfb

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ℕ) : 0 < qDen c := Nat.succ_pos _
end Scott1980.Neighborhood
