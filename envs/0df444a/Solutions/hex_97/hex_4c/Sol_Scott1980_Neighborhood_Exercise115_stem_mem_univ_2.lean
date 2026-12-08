-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise115.stem_mem_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:12:55.561378+00:00
-- url     : https://prove2.me/submissions/18b39cee-9c48-4846-8990-da342aecae8e

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
theorem solution : stem.mem Set.univ := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold stem.mem; try unfold Set.univ; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
