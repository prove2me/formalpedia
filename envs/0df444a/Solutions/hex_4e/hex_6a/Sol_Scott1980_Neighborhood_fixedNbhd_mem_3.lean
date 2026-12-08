-- Prove2me | solution 3 for Scott1980.Neighborhood.fixedNbhd_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:30.177257+00:00
-- url     : https://prove2.me/submissions/248e915d-661f-4d64-b607-ada62daf5aea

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fixedNbhd; try unfold mem; try unfold E.mem; first | tauto | simp_all | grind | aesop)
