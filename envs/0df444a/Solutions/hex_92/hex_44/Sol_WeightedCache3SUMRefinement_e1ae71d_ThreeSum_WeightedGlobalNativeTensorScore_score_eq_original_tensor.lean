-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalNativeTensorScore.score_eq_original_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T12:50:49.49184+00:00
-- url     : https://prove2.me/submissions/6a56644d-b663-42a1-aed1-a4c9aa7aa17d

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_14.hex_71.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryTensorFactoryScaled
import Definitions.hex_63.hex_2b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryNativePairMoments
import Definitions.hex_0c.hex_2e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryNativeTensorScore
import Theorems.hex_8f.hex_98.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalNativeTensorScore_packed_digits
import Theorems.hex_5e.hex_d1.Thm_ThreeSum_TernaryPhysicalSources_convolution_histograms
import Theorems.hex_70.hex_46.Thm_ThreeSum_TernaryPhysicalTensorChannels_fourth_tensor_on_physical_records
import Theorems.hex_ab.hex_03.Thm_ThreeSum_TernaryWeightedPhysicalSources_convolution_histograms


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalNativeTensorScore
open TernaryJointType WeightedGlobalNativePairMoments
open LightWeightedGlobalTensorFactory LightTernaryPairedPolynomial
open scoped BigOperators
set_option maxHeartbeats 1500000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalNativeTensorScore
theorem _root_.solution {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (J : ℕ) (L R : ℕ→ℕ→ℤ) (i : ℕ) (a b c d : Fin (J+2)) :
    score S J L R i (tensorIndex (J+2) a.val b.val c.val d.val)=
      TernaryConvolution.factorial (S.front.Q i)*
        TernaryPairedTensor.tensor (originalLeft S J L i) (originalRight S J R i) a b c d := by
  have hdigit := packed_digits (by omega : 0<J+2) a.isLt b.isLt c.isLt d.isLt
  have hphysical := TernaryPhysicalTensorChannels.fourth_tensor_on_physical_records
    (leftSet S i) (rightSet S i) (leftWord S) (rightWord S)
    (fun pair (a : Fin (J+2)) => L pair.1 a.val)
    (fun pair (a : Fin (J+2)) => R pair.1 a.val) a b c d (S.front.Q i)
  rw [TernaryWeightedPhysicalSources.convolution_histograms] at hphysical
  unfold score leftWeights rightWeights LightWeightedGlobalTensorDriver.digit
  rw [hdigit.1,hdigit.2.1,hdigit.2.2.1,hdigit.2.2.2]
  exact congrArg (fun z => TernaryConvolution.factorial (S.front.Q i)*z) hphysical
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalNativeTensorScore
