-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise516.expand_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:28:22.173634+00:00
-- url     : https://prove2.me/submissions/b976208a-cdb9-46c1-aa0b-cbd53dff1e20

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (b : Bool) (σ : Str) : expand (b :: σ) = b :: (!b) :: expand σ := rfl
end Scott1980.Neighborhood.Exercise516
