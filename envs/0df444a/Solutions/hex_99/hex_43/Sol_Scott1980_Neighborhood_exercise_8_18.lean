-- Prove2me | solution 1 for Scott1980.Neighborhood.exercise_8_18
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:48.993831+00:00
-- url     : https://prove2.me/submissions/3289e25c-1628-4490-9808-4d2d83598e3d

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_b7.hex_13.Def_Scott1980_Neighborhood_Exercise818
import Theorems.hex_ab.hex_cb.Thm_Scott1980_Neighborhood_isProjection_combinators
import Theorems.hex_53.hex_18.Thm_Scott1980_Neighborhood_finitaryProjection_sumComb
import Theorems.hex_d1.hex_93.Thm_Scott1980_Neighborhood_finitaryProjection_prodComb
import Theorems.hex_15.hex_c1.Thm_Scott1980_Neighborhood_finitaryProjection_arrowComb
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem solution {a b : ApproximableMap U U} (ha : IsProjection a) (hb : IsProjection b) :
    (IsProjection (sumComb a b) ∧ IsProjection (prodComb a b) ∧ IsProjection (arrowComb a b)) ∧
      (IsFinitaryProjection a → IsFinitaryProjection b →
        IsFinitaryProjection (sumComb a b) ∧ IsFinitaryProjection (prodComb a b) ∧
          IsFinitaryProjection (arrowComb a b)) := by
  exact ⟨isProjection_combinators ha hb, fun ha' hb' =>
    ⟨finitaryProjection_sumComb a b ha' hb',
     finitaryProjection_prodComb a b ha' hb',
     finitaryProjection_arrowComb a b ha' hb'⟩⟩
