-- Prove2me | solution 2 for ThreeSum.TernaryMomentSchedule.aggregate_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:24.437678+00:00
-- url     : https://prove2.me/submissions/fced7c62-521c-4d5d-83de-af1376a805bb

import Mathlib
import Definitions.hex_55.hex_b7.Def_Submission_ThreeSum_TernaryWeightChannels
import Definitions.hex_a2.hex_4f.Def_Submission_ThreeSum_TernaryMomentSchedule
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryMomentSchedule
open Finset TernaryJointType
open scoped BigOperators
theorem solution (score : ℕ→ℕ→ℕ→ℤ) (k i : ℕ) :
    aggregate [] score k i=0 := by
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
  | (try unfold aggregate; try unfold score; first | rfl | simp_all | ring | omega | grind | aesop)
