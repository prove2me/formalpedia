-- Prove2me | solution 2 for ThreeSum.WantedPairs.count_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:03.118721+00:00
-- url     : https://prove2.me/submissions/80073409-911c-46dd-ad39-854d2eac7104

import Mathlib
import Definitions.hex_e2.hex_d9.Def_Submission_ThreeSum_SourceBucketView
import Definitions.hex_99.hex_d2.Def_Submission_ThreeSum_RawAKeyLists
import Definitions.hex_69.hex_a7.Def_Submission_ThreeSum_LightResidues
import Definitions.hex_37.hex_9d.Def_Submission_ThreeSum_WantedPairs
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
attribute [local simp] ThreeSum.LightHistogram.count_zero


set_option autoImplicit false
open ThreeSum ThreeSum.WantedPairs
open Light SourceBuckets
open scoped BigOperators
set_option maxHeartbeats 1200000
theorem solution (left right : ℕ → ℕ) (NR : ℕ) : count left right NR 0=0 := by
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
  | (try unfold count; try unfold left; try unfold right; first | rfl | simp_all | ring | omega | grind | aesop)
