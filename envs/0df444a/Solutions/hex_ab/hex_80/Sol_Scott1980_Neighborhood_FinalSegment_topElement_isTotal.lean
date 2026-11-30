-- Prove2me | solution 1 for Scott1980.Neighborhood.FinalSegment.topElement_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:29.542359+00:00
-- url     : https://prove2.me/submissions/578b4593-7af2-4a53-aae5-d1cccbe71d9e

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Definitions.hex_fc.hex_6d.Def_Scott1980_Neighborhood_Exercise125
import Theorems.hex_05.hex_18.Thm_Scott1980_Neighborhood_FinalSegment_le_topElement

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.FinalSegment
open NeighborhoodSystem
variable {Δ : Type*} [LinearOrder Δ] [Nonempty Δ]
variable [WellFoundedLT Δ]
omit [WellFoundedLT Δ]
namespace Scott1980.Neighborhood.FinalSegment
theorem _root_.solution : (finalSegmentSystem Δ).IsTotal (topElement (Δ := Δ)) :=
  fun y _ => le_topElement y
end Scott1980.Neighborhood.FinalSegment
