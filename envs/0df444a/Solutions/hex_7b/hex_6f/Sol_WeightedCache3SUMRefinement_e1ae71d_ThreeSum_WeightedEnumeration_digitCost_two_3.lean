-- Prove2me | solution 3 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:08.530116+00:00
-- url     : https://prove2.me/submissions/ae7ca66d-80aa-4a98-b941-7b7ef77f9e79

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_19.hex_bf.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Enumeration
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration
theorem solution : digitCost 2 = 2740 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold digitCost; first | rfl | ring | abel | norm_num | simp_all | grind)
