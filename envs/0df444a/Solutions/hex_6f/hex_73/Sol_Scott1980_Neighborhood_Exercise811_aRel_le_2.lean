-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise811.aRel_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:28.221135+00:00
-- url     : https://prove2.me/submissions/f6affaa9-0f91-4bd0-a165-4e7d85dc29e9

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_bf.hex_8b.Def_Scott1980_Neighborhood_Exercise811

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise811
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise811
theorem _root_.solution {r s : ℚ} (h : r < s ∨ (r = 1 ∧ s = 1)) : r ≤ s := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact h.le
  · exact le_rfl
end Scott1980.Neighborhood.Exercise811
