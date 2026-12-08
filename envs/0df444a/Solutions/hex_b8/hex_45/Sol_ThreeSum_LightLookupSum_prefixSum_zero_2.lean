-- Prove2me | solution 2 for ThreeSum.LightLookupSum.prefixSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:20.973186+00:00
-- url     : https://prove2.me/submissions/3f1bb86c-629e-497b-a0dc-84d75f53776b

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_f2.hex_69.Def_Submission_ThreeSum_LightLookupSum
set_option autoImplicit false
open ThreeSum ThreeSum.LightLookupSum
open Light Finset
open scoped BigOperators
theorem solution (f key : ℕ → ℕ) : prefixSum f key 0 = 0 := by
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
  | (try unfold prefixSum; try unfold key; first | rfl | simp_all | ring | omega | grind | aesop)
