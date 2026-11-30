-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.lift_otimes_lift_iso_lift_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:48:33.314443+00:00
-- url     : https://prove2.me/submissions/8d5e73f9-8e62-4d26-a2f0-8050c4e9ef55

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {A B C : ScottSys}
variable {D E : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution :
    (D.lift.otimes E.lift).sys ≅ᴰ (D.prod E).lift.sys := ⟨liftProdEquiv⟩
end Scott1980.Neighborhood.Exercise619
