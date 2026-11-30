-- Prove2me | solution 1 for Scott1980.Neighborhood.RatInterval.ratIntervalSystem_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:27.478044+00:00
-- url     : https://prove2.me/submissions/68724a6c-3a21-42d9-9e81-c5c9147cfcbb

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
namespace Scott1980.Neighborhood.RatInterval
theorem _root_.solution {X : Set ℝ} :
    ratIntervalSystem.mem X ↔ ratIntervalMem X := Iff.rfl
end Scott1980.Neighborhood.RatInterval
