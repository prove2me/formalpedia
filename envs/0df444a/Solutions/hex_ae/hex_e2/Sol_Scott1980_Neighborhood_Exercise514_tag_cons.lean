-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise514.tag_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:08:50.745914+00:00
-- url     : https://prove2.me/submissions/a1a8be0a-6cfe-4b2a-b2fd-23e5d0978d88

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513
namespace Scott1980.Neighborhood.Exercise514
theorem _root_.solution (n : ℕ) (ns : List ℕ) (m : ℕ) :
    tag (n :: ns) m = num (n + 1) (tag ns m) := rfl
end Scott1980.Neighborhood.Exercise514
