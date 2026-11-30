-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory.Built.transfer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T12:38:16.55782+00:00
-- url     : https://prove2.me/submissions/eb36263d-7797-426c-8713-b8a21d0189b8

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_f3.hex_bc.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedScore
import Definitions.hex_ef.hex_f3.Def_Submission_ThreeSum_TernaryPhysicalDigitSpan
import Definitions.hex_75.hex_88.Def_Submission_ThreeSum_TernaryWantedBatchCount
import Definitions.hex_14.hex_71.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryTensorFactoryScaled
import Definitions.hex_0c.hex_2e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryNativeTensorScore
import Definitions.hex_cc.hex_43.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Theorems.hex_70.hex_11.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalSeedScoreFactory_BuiltO_transfer
import Theorems.hex_1d.hex_2c.Thm_Light_Seg_of_kept
import Theorems.hex_b4.hex_5a.Thm_ThreeSum_LightTernaryPreparedState_Snapshot_transfer
import Theorems.hex_7e.hex_6c.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPreparedState_Snapshot_transfer


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory
open Light
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {lim : Limits}
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory
namespace Built
theorem _root_.solution {C : Config} {D : Data C} {depth R S cap V cutoff : ℕ}
    {raws : List ℤ} {words maps : List ℕ} {μ ν ξ : ℕ → ℤ}
    (G : AppendGuard C D lim depth μ) (W : WantedGuard C D lim depth R S cap V raws words maps μ)
    (H : Built C D R S raws words maps μ ν) (K : Kept ν ξ cutoff)
    (hcut : C.wanted+(D.wantedRows R S raws words maps).length≤cutoff) :
    Built C D R S raws words maps μ ξ := by
  exact ⟨H.1.transfer G K (by have := W.targetEnd; omega),H.2.of_kept K hcut⟩
end Built
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory
