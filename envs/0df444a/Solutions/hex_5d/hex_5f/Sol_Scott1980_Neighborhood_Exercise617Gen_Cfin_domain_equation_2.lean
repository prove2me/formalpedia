-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise617Gen.Cfin_domain_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:43:45.543169+00:00
-- url     : https://prove2.me/submissions/fa341771-2815-4558-b860-9b9bcd438840

import Definitions.hex_5a.hex_f0.Def_Scott1980_Neighborhood_Exercise617
import Definitions.hex_63.hex_c6.Def_Scott1980_Neighborhood_Exercise617Gen
import Theorems.hex_0c.hex_67.Thm_Scott1980_Neighborhood_Exercise617Gen_Cn_domain_equation

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise617Gen
set_option linter.unusedSectionVars false
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
variable {A : Type} [DecidableEq A]
namespace Scott1980.Neighborhood.Exercise617Gen
theorem _root_.solution (n : ℕ) : Cn (Fin (n + 1)) ≅ᴰ CCn (Fin (n + 1)) :=
  Cn_domain_equation (Fin (n + 1))
end Scott1980.Neighborhood.Exercise617Gen
