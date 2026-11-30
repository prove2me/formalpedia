-- Prove2me | solution 1 for Scott1980.Neighborhood.sum_trianglelefteq_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:16:39.40414+00:00
-- url     : https://prove2.me/submissions/a30d6712-e311-4096-8b14-0684dcc4d9eb

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_93.hex_a5.Thm_Scott1980_Neighborhood_prod_left_trianglelefteq
import Theorems.hex_98.hex_cb.Thm_Scott1980_Neighborhood_prod_right_trianglelefteq
import Theorems.hex_30.hex_9c.Thm_Scott1980_Neighborhood_prod_trianglelefteq_of
import Theorems.hex_8c.hex_e8.Thm_Scott1980_Neighborhood_sum_trianglelefteq_prodT
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_89.hex_d7.Thm_Scott1980_Neighborhood_trianglelefteq_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α} (hE : ∀ X, E.mem X → X.Nonempty)
namespace Scott1980.Neighborhood
theorem _root_.solution (hT : TD ⊴ E) (hArrow : funSpace E E ⊴ E) :
    sum E E hE hE ⊴ E := by
  have hPE : prod E E ⊴ E := prod_trianglelefteq_of hT hArrow
  exact trianglelefteq_trans
    (trianglelefteq_trans (sum_trianglelefteq_prodT hE) (prod_left_trianglelefteq (prod E E) hT))
    (trianglelefteq_trans (prod_right_trianglelefteq E hPE) hPE)
end Scott1980.Neighborhood
