-- Prove2me | solution 1 for Scott1980.Neighborhood.combineFound2_found_le_one
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:10:07.159875+00:00
-- url     : https://prove2.me/submissions/05e4c7da-c1a4-469d-987b-5ff10ba76f12

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718

theorem solution {γ : Type*} {W : NeighborhoodSystem γ}
    {Q : ComputablePresentation W} (hUnion : IsComputableUnion Q) {r0 r1 : ℕ}
    (h0 : r0.unpair.1 ≤ 1) (h1 : r1.unpair.1 ≤ 1) :
    (combineFound2 hUnion r0 r1).unpair.1 ≤ 1 := by
  unfold combineFound2
  rcases (by omega : r0.unpair.1 = 0 ∨ r0.unpair.1 = 1) with h0' | h0' <;>
    rcases (by omega : r1.unpair.1 = 0 ∨ r1.unpair.1 = 1) with h1' | h1' <;>
    simp [h0', h1']
