-- Prove2me | solution 1 for Scott1980.Neighborhood.finitaryProjection_sumComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:47.725404+00:00
-- url     : https://prove2.me/submissions/792251c0-f64c-4b40-87c8-51868d0d95b6

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Theorems.hex_cb.hex_2e.Thm_Scott1980_Neighborhood_finitary_sumComb
import Theorems.hex_68.hex_56.Thm_Scott1980_Neighborhood_isProjection_sumComb


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
variable (a b : ApproximableMap U U)
namespace Scott1980.Neighborhood
theorem _root_.solution (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitaryProjection (sumComb a b) :=
  ⟨isProjection_sumComb ha.1 hb.1, finitary_sumComb a b ha hb⟩
end Scott1980.Neighborhood
