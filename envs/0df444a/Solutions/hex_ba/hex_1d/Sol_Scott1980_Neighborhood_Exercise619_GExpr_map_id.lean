-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.GExpr.map_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:23.230062+00:00
-- url     : https://prove2.me/submissions/37d3aca0-8d07-4002-9675-72d505b9901b

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_ac.hex_27.Thm_Scott1980_Neighborhood_Exercise619_oplusMapTok_id
import Theorems.hex_bd.hex_7a.Thm_Scott1980_Neighborhood_Exercise619_otimesMapTok_id
import Theorems.hex_bc.hex_07.Thm_Scott1980_Neighborhood_Exercise619_prodMapTok_id
import Theorems.hex_65.hex_68.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_id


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
theorem _root_.solution : (T : GExpr) → (X : ScottSys) → T.map (idMap X.sys) = idMap (T.obj X).sys
  | .const _, _ => rfl
  | .var, _ => rfl
  | .sum a b, X => by
      show sumMapTok (a.map (idMap X.sys)) (b.map (idMap X.sys)) = idMap ((a.obj X).sum (b.obj X)).sys
      rw [solution a X, solution b X, sumMapTok_id]
  | .prod a b, X => by
      show prodMapTok (a.map (idMap X.sys)) (b.map (idMap X.sys)) = idMap ((a.obj X).prod (b.obj X)).sys
      rw [solution a X, solution b X, prodMapTok_id]
  | .oplus a b, X => by
      show oplusMapTok (a.map (idMap X.sys)) (b.map (idMap X.sys))
          = idMap ((a.obj X).oplus (b.obj X)).sys
      rw [solution a X, solution b X, oplusMapTok_id]
  | .otimes a b, X => by
      show otimesMapTok (a.map (idMap X.sys)) (b.map (idMap X.sys))
          = idMap ((a.obj X).otimes (b.obj X)).sys
      rw [solution a X, solution b X, otimesMapTok_id]
end GExpr
end Scott1980.Neighborhood.Exercise619
