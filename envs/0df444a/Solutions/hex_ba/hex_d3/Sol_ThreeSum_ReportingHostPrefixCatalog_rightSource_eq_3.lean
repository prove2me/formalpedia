-- Prove2me | solution 3 for ThreeSum.ReportingHostPrefixCatalog.rightSource_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:25:32.50084+00:00
-- url     : https://prove2.me/submissions/de0fa4aa-eda4-494f-942f-f681cebca627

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rightSource; try unfold shift; try unfold rightSourceOf; first | rfl | omega | ring | norm_num | simp_all | grind)
