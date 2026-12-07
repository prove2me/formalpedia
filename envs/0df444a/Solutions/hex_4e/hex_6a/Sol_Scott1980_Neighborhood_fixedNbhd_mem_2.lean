-- Prove2me | solution 2 for Scott1980.Neighborhood.fixedNbhd_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:20:13.878484+00:00
-- url     : https://prove2.me/submissions/4440d5be-e7b5-4ee4-8ace-0eefe7d57a9e

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
theorem solution {a : ApproximableMap E E} {X : Set α} :
    (fixedNbhd a).mem X ↔ E.mem X ∧ a.rel X X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
