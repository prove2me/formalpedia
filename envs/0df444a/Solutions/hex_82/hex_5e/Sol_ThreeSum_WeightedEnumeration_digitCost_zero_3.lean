-- Prove2me | solution 3 for ThreeSum.WeightedEnumeration.digitCost_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:15.510818+00:00
-- url     : https://prove2.me/submissions/8af31496-3318-475d-bae4-186341825fce

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_22.hex_14.Def_Submission_Weighted_Enumeration
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedEnumeration
theorem solution : digitCost 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold digitCost; first | rfl | simp_all | ring | omega | grind | aesop)
