-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise425.C1_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:12.998219+00:00
-- url     : https://prove2.me/submissions/fce70e18-8714-47b4-9201-a29a8a7bff35

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
theorem solution {X : Set ℕ} : C1.mem X ↔ memC1 X := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold C1.mem; try unfold memC1; first | tauto | simp_all | grind | aesop)
