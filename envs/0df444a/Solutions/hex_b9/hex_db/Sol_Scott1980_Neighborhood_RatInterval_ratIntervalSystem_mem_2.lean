-- Prove2me | solution 2 for Scott1980.Neighborhood.RatInterval.ratIntervalSystem_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:15.427297+00:00
-- url     : https://prove2.me/submissions/3e0c0c8d-f9de-4c4c-9c57-d81c017c58bb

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
