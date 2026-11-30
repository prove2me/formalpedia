-- Prove2me | solution 2 for Scott1980.Neighborhood.Cofinite.ofExcluded_univ_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:15.553245+00:00
-- url     : https://prove2.me/submissions/3d4ce8b4-a000-4189-b5a6-da90390a3c76

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_dd.Def_Scott1980_Neighborhood_Exercise116
import Theorems.hex_3c.hex_4d.Thm_Scott1980_Neighborhood_Cofinite_le_ofExcluded_univ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Cofinite
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Cofinite
theorem _root_.solution : cofiniteSystem.IsTotal (ofExcluded Set.univ) :=
  fun y _ => le_ofExcluded_univ y
end Scott1980.Neighborhood.Cofinite
