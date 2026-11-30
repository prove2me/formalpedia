-- Prove2me | solution 1 for ThreeSum.LightWeightedGlobalSeedScoreFactory.runSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T15:32:40.6228+00:00
-- url     : https://prove2.me/submissions/521a0700-51c4-44d5-a6cd-70ca4bd1b1e7

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_8a.hex_48.Def_Submission_Weighted_Global_LightTernarySeedScore
import Definitions.hex_ef.hex_f3.Def_Submission_ThreeSum_TernaryPhysicalDigitSpan
import Definitions.hex_75.hex_88.Def_Submission_ThreeSum_TernaryWantedBatchCount
import Definitions.hex_d1.hex_8f.Def_Submission_Weighted_Global_LightTernaryTensorFactoryScaled
import Definitions.hex_74.hex_4a.Def_Submission_Weighted_Global_TernaryNativeTensorScore
import Definitions.hex_5e.hex_3f.Def_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Theorems.hex_df.hex_ff.Thm_Light_SegN_read
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_1f.hex_0d.Thm_ThreeSum_SourceBucketView_read
import Theorems.hex_4e.hex_7d.Thm_ThreeSum_WeightedFrontendResources_controls
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalSeedScoreFactory
open Light
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {lim : Limits}
namespace ThreeSum.LightWeightedGlobalSeedScoreFactory
theorem _root_.solution {C : Config} [Fact C.p.Prime] {D : Data C} {depth : ℕ} {μ : ℕ → ℤ}
    (G : AppendGuard C D lim depth μ) (H : SpanGuard C D lim μ) :
    Meets lim LightStoredSpan.program 6 (depth+1) [C.catalog,C.catalogRows,C.J,C.row] μ
      (LightSpanCatalogTest.time C.J C.catalogRows) (fun r ν => r=D.flag ∧ ν=μ) := by
  exact LightStoredSpan.program_admissible_meets μ D.catalog
    (TernaryPhysicalDigitSpan.physicalDigits D.logicalRow)
    (D.logicalRows.map (TernaryPhysicalDigitSpan.reversal C.J)) H.represents G.spaceWord H.catalogSpace
    (by have := G.rowBefore; have := G.BC; have := G.CO; have := G.outScratch; have := G.scratchSpace; omega)
    H.controls H.pword H.bounded H.read
    (by intro i hi; rw [G.coeffRead i (by omega),H.digits i hi]) (by have := G.depth; omega)
end ThreeSum.LightWeightedGlobalSeedScoreFactory
