-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.exists_simultaneous_subsystems
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:21.793843+00:00
-- url     : https://prove2.me/submissions/a01bcc81-1ae1-4877-9f61-a6725308116d

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
import Theorems.hex_0c.hex_b3.Thm_Scott1980_Neighborhood_Exercise624_Dsol_subsystem
import Theorems.hex_84.hex_e0.Thm_Scott1980_Neighborhood_Exercise624_Esol_subsystem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution :
    ∃ D E : ScottSys, D.sys ◁ (D.sum (D.prod E)).sys ∧ E.sys ◁ (D.sum E).sys :=
  ⟨Dsol, Esol, Dsol_subsystem, Esol_subsystem⟩
end Scott1980.Neighborhood.Exercise624
