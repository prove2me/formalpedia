-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.GExpr.obj_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:23:02.560993+00:00
-- url     : https://prove2.me/submissions/adbe3a9c-c0ba-4d1f-9732-5448d49bf787

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_51.hex_f6.Thm_Scott1980_Neighborhood_Exercise619_oplusTok_subsystem
import Theorems.hex_d8.hex_51.Thm_Scott1980_Neighborhood_Exercise619_otimesTok_subsystem
import Theorems.hex_9d.hex_e3.Thm_Scott1980_Neighborhood_Exercise619_prodTok_subsystem
import Theorems.hex_63.hex_70.Thm_Scott1980_Neighborhood_Exercise619_sumTok_subsystem
import Theorems.hex_dd.hex_15.Thm_Scott1980_Neighborhood_Isomorphic_refl
import Theorems.hex_2e.hex_a8.Thm_Scott1980_Neighborhood_Subsystem_refl


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace GExpr
theorem _root_.solution : (T : GExpr) → {X Y : ScottSys} → X.sys ◁ Y.sys →
    (T.obj X).sys ◁ (T.obj Y).sys
  | .const D, _, _, _ => Subsystem.refl D.sys
  | .var, _, _, h => h
  | .sum a b, _, _, h => sumTok_subsystem (solution a h) (solution b h)
  | .prod a b, _, _, h => prodTok_subsystem (solution a h) (solution b h)
  | .oplus a b, _, _, h => oplusTok_subsystem (solution a h) (solution b h)
  | .otimes a b, _, _, h => otimesTok_subsystem (solution a h) (solution b h)
end GExpr
end Scott1980.Neighborhood.Exercise619
