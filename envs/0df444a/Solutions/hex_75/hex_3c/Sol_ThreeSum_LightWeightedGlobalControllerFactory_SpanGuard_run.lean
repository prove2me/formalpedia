-- Prove2me | solution 1 for ThreeSum.LightWeightedGlobalControllerFactory.SpanGuard.run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T21:17:50.921848+00:00
-- url     : https://prove2.me/submissions/a0b48c88-15e6-489d-928f-5b1f0fbd6085

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_5e.hex_3f.Def_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Definitions.hex_74.hex_4a.Def_Submission_Weighted_Global_TernaryNativeTensorScore
import Definitions.hex_b3.hex_f7.Def_Submission_Weighted_Global_LightTernarySeedController
import Definitions.hex_c3.hex_62.Def_Submission_Weighted_Global_LightTernaryControllerFactory
import Theorems.hex_df.hex_ff.Thm_Light_SegN_read
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_1f.hex_0d.Thm_ThreeSum_SourceBucketView_read
import Theorems.hex_4e.hex_7d.Thm_ThreeSum_WeightedFrontendResources_controls
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalControllerFactory
open Light LightWeightedGlobalSeedScoreFactory
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
namespace ThreeSum.LightWeightedGlobalControllerFactory
namespace SpanGuard
theorem _root_.solution {C : Config} [Fact C.p.Prime] {D : Data C} {lim : Limits}
    {depth newSpan : ℕ} {μ : ℕ→ℤ} (G : SpanGuard C D lim depth newSpan μ) :
    Meets lim LightStoredSpan.program 1 depth [C.catalog,C.catalogRows,C.row,newSpan,C.J,C.p]
      μ (LightSpanCatalogStep.time C.J C.p C.catalogRows) (fun _ ν=>SpanDone C D newSpan μ ν) :=by
  exact LightStoredSpan.program_step_meets μ D.catalog
    (TernaryPhysicalDigitSpan.physicalDigits D.logicalRow)
    (D.logicalRows.map (TernaryPhysicalDigitSpan.reversal C.J)) G.represents G.rowsPos
    G.spaceWord G.source G.row G.output G.word G.controls G.bounded G.read G.rowRead G.depth
end SpanGuard
end ThreeSum.LightWeightedGlobalControllerFactory
