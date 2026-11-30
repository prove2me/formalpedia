-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.mulElem_mono_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:38.601913+00:00
-- url     : https://prove2.me/submissions/3489761b-769c-4c2f-89ec-f60739210ccb

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (x : Ssys.Element) : Monotone (mulElem x) := by
  rintro y y' hyy' Z ⟨hInS, X, hX, Y, hY, hsub⟩
  exact ⟨hInS, X, hX, Y, hyy' Y hY, hsub⟩
end Scott1980.Neighborhood.Exercise722
