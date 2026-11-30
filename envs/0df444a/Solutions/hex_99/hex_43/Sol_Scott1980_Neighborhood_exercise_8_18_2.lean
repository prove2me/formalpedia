-- Prove2me | solution 2 for Scott1980.Neighborhood.exercise_8_18
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:14.709505+00:00
-- url     : https://prove2.me/submissions/a5f25ea3-4d21-4bb5-a176-65046e41f32f

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_b7.hex_13.Def_Scott1980_Neighborhood_Exercise818
import Theorems.hex_05.hex_2f.Thm_Scott1980_Neighborhood_finitaryProjection_combinators
import Theorems.hex_ab.hex_cb.Thm_Scott1980_Neighborhood_isProjection_combinators


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : ApproximableMap U U} (ha : IsProjection a) (hb : IsProjection b) :
    (IsProjection (sumComb a b) ∧ IsProjection (prodComb a b) ∧ IsProjection (arrowComb a b)) ∧
      (IsFinitaryProjection a → IsFinitaryProjection b →
        IsFinitaryProjection (sumComb a b) ∧ IsFinitaryProjection (prodComb a b) ∧
          IsFinitaryProjection (arrowComb a b)) :=
  ⟨isProjection_combinators ha hb, fun hfa hfb => finitaryProjection_combinators hfa hfb⟩
end Scott1980.Neighborhood
