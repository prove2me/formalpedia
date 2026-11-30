-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_aSharp
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:05.899965+00:00
-- url     : https://prove2.me/submissions/cc240824-8261-4bb3-82d6-847cad349e62

import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_bd.hex_5e.Thm_Scott1980_Neighborhood_isProjection_aSharp
import Theorems.hex_36.hex_7e.Thm_Scott1980_Neighborhood_isFinitary_aSharp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example61 Proposition77 Exercise717 Exercise510
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem solution {a : ApproximableMap U U} (ha : IsFinitaryProjection a) :
    IsFinitaryProjection (aSharp a) := by
  exact ⟨isProjection_aSharp ha.1, isFinitary_aSharp ha⟩
