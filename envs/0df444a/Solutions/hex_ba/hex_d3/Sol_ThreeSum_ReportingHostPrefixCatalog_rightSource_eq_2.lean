-- Prove2me | solution 2 for ThreeSum.ReportingHostPrefixCatalog.rightSource_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:22:09.888573+00:00
-- url     : https://prove2.me/submissions/834500d0-956f-4c04-8d30-9a63288fc029

import Definitions.hex_14.hex_4d.Def_Submission_ThreeSum_LightReportingSuffixBoxes
import Definitions.hex_c2.hex_49.Def_Submission_ThreeSum_LocalGraph
import Definitions.hex_d5.hex_47.Def_Submission_ThreeSum_ReportingHostPrefixCatalog
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostPrefixCatalog
open Finset LocalGraph LayerCounts BlockRows BlockIndex BlockIndexedQuery
open BlockEncoding BlockForced GlobalEncoding StoredReporting ReportingHostSuffix
set_option linter.unusedSectionVars false
variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
theorem solution {h J : ℕ} (P shift : ℤ) (C : Finset γ) (c : γ → ℤ) (q : GlobalOutput h J) :
    rightSource P shift C c q = rightSourceOf (outputOccurrences q) P shift C c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
