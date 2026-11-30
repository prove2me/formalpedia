-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.FExpr.map_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:06.250252+00:00
-- url     : https://prove2.me/submissions/dfdcca35-5eac-4f17-b5a0-dc7bd36d7e6d

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Theorems.hex_b2.hex_fe.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_mono
import Theorems.hex_af.hex_66.Thm_Scott1980_Neighborhood_Exercise619_prodMapTok_mono

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace FExpr
theorem _root_.solution : (T : FExpr) → {X Y : ScottSys} → {f f' : ApproximableMap X.sys Y.sys} →
    f ≤ f' → T.map f ≤ T.map f'
  | .const _, _, _, _, _, _ => le_rfl
  | .var, _, _, _, _, h => h
  | .sum T₀ T₁, _, _, _, _, h => sumMapTok_mono (solution T₀ h) (solution T₁ h)
  | .prod T₀ T₁, _, _, _, _, h => prodMapTok_mono (solution T₀ h) (solution T₁ h)
end FExpr
end Scott1980.Neighborhood.Exercise619
