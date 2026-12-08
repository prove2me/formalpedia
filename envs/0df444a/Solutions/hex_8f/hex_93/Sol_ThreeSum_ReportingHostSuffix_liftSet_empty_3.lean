-- Prove2me | solution 3 for ThreeSum.ReportingHostSuffix.liftSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:28.986483+00:00
-- url     : https://prove2.me/submissions/08f0df28-9e25-4274-8c18-678e5538d919

import Definitions.hex_ce.hex_5c.Def_Submission_ThreeSum_LightBlockBoxes
import Definitions.hex_29.hex_0a.Def_Submission_ThreeSum_ReportingHostSuffix
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostSuffix
open Finset ThreeSum.SubsetAddress BlockIndexedQuery BlockRows BlockIndex BlockForced
open GlobalEncoding LocalCoverBounds StoredReporting LightBlockQuery
open scoped BigOperators
theorem solution {W V offset : ℕ} (hfit : offset+V ≤ W) :
    liftSet hfit ∅ = ∅ := by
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
  | (try unfold liftSet; first | rfl | simp_all | ring | omega | grind | aesop)
