-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise421.addIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:51:23.458439+00:00
-- url     : https://prove2.me/submissions/b2c00034-5ee9-48c4-80e1-f00c39263700

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution (m n : ℕ) : (addIso m n : ℕ) = m + n := rfl
end Scott1980.Neighborhood.Exercise421
