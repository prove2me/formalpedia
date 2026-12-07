-- Prove2me | solution 2 for ThreeSum.ReportingHostSuffix.liftSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:29.514086+00:00
-- url     : https://prove2.me/submissions/5c48b7c5-b2ea-4310-a72a-2d0012d4d7c5

import Definitions.hex_ce.hex_5c.Def_Submission_ThreeSum_LightBlockBoxes
import Definitions.hex_29.hex_0a.Def_Submission_ThreeSum_ReportingHostSuffix
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostSuffix
open Finset ThreeSum.SubsetAddress BlockIndexedQuery BlockRows BlockIndex BlockForced
open GlobalEncoding LocalCoverBounds StoredReporting LightBlockQuery
open scoped BigOperators
theorem solution {W V offset : ℕ} (hfit : offset+V ≤ W) :
    liftSet hfit ∅ = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
