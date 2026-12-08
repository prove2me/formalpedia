-- Prove2me | solution 3 for Scott1980.Neighborhood.Example15.mem_iff_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:51:52.478331+00:00
-- url     : https://prove2.me/submissions/9fbd1636-9240-40d6-95e0-6ae39c053ae2

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15
open NeighborhoodSystem
theorem solution (X : Set Token) : neighborhoodSystem.mem X ↔ X.Nonempty := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold neighborhoodSystem.mem; try unfold X.Nonempty; first | tauto | simp_all | grind | aesop)
