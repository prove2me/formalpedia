-- Prove2me | solution 1 for ThreeSum.SourceBuckets.offset_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:37:38.755644+00:00
-- url     : https://prove2.me/submissions/6fddb6bd-475f-48f3-b04f-c86d5a472f50

import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Definitions.hex_b5.hex_14.Def_Submission_ThreeSum_SourceBuckets
import Theorems.hex_04.hex_39.Thm_ThreeSum_SourceBuckets_offset_mono
import Theorems.hex_e8.hex_31.Thm_ThreeSum_SourceBuckets_offset_total

set_option autoImplicit false
open ThreeSum ThreeSum.SourceBuckets
open Finset LightHistogram
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
namespace ThreeSum.SourceBuckets
theorem _root_.solution {key : ℕ → ℕ} {N M r : ℕ} (hkey : ∀ i < N, key i < M) (hr : r ≤ M) :
    offset key N r ≤ N := by
  exact (offset_mono key N hr).trans_eq (offset_total hkey)
end ThreeSum.SourceBuckets
