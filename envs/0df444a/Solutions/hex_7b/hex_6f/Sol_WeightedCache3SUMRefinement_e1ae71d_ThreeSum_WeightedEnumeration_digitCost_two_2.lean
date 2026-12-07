-- Prove2me | solution 2 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:59.683374+00:00
-- url     : https://prove2.me/submissions/b1068766-c1b1-42b6-aebc-1601e15526e9

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_19.hex_bf.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Enumeration
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration
theorem solution : digitCost 2 = 2740 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
