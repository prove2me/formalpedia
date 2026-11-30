-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.FExpr.obj_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:05.255141+00:00
-- url     : https://prove2.me/submissions/a3544405-978e-49e0-9b1c-c13028f65035

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Theorems.hex_63.hex_70.Thm_Scott1980_Neighborhood_Exercise619_sumTok_subsystem
import Theorems.hex_9d.hex_e3.Thm_Scott1980_Neighborhood_Exercise619_prodTok_subsystem
import Theorems.hex_dd.hex_15.Thm_Scott1980_Neighborhood_Isomorphic_refl
import Theorems.hex_2e.hex_a8.Thm_Scott1980_Neighborhood_Subsystem_refl


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace FExpr
theorem _root_.solution : (T : FExpr) → {X Y : ScottSys} → X.sys ◁ Y.sys →
    (T.obj X).sys ◁ (T.obj Y).sys
  | .const D, _, _, _ => Subsystem.refl D.sys
  | .var, _, _, h => h
  | .sum T₀ T₁, _, _, h => sumTok_subsystem (solution T₀ h) (solution T₁ h)
  | .prod T₀ T₁, _, _, h => prodTok_subsystem (solution T₀ h) (solution T₁ h)
end FExpr
end Scott1980.Neighborhood.Exercise619
