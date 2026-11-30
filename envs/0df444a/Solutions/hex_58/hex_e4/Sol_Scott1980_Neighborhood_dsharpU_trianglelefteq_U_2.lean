-- Prove2me | solution 2 for Scott1980.Neighborhood.dsharpU_trianglelefteq_U
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:57.744637+00:00
-- url     : https://prove2.me/submissions/6783ee74-a56e-4be1-890d-5d91e1073983

import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Theorems.hex_da.hex_24.Thm_Scott1980_Neighborhood_iSharp_comp_jSharp_le
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example61 Proposition77 Exercise717 Exercise510
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
namespace Scott1980.Neighborhood
theorem _root_.solution : Dsharp U U_mem_nonempty ⊴ U :=
  trianglelefteq_of_projectionPair iSharp jSharp jSharp_comp_iSharp iSharp_comp_jSharp_le
end Scott1980.Neighborhood
