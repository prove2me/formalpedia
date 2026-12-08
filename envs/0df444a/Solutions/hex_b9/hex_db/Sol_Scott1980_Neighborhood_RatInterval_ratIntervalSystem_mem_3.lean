-- Prove2me | solution 3 for Scott1980.Neighborhood.RatInterval.ratIntervalSystem_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:53.86796+00:00
-- url     : https://prove2.me/submissions/4bc67abd-a1d9-40d7-a601-d8581f8455b4

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import Definitions.hex_38.hex_ff.Def_Scott1980_Neighborhood_Exercise117
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.RatInterval
open NeighborhoodSystem
theorem solution {X : Set ℝ} :
    ratIntervalSystem.mem X ↔ ratIntervalMem X := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ratIntervalSystem.mem; try unfold ratIntervalMem; first | tauto | simp_all | grind | aesop)
