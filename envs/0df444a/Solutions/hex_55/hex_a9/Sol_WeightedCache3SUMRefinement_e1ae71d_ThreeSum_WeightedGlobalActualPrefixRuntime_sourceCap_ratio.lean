-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualPrefixRuntime.sourceCap_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T13:55:42.722097+00:00
-- url     : https://prove2.me/submissions/04192f44-29a7-469d-b12c-89e52b2d48aa

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_f0.hex_3d.Def_Submission_ThreeSum_LightTernarySourceHostBudget
import Definitions.hex_a6.hex_c5.Def_Submission_ThreeSum_TernaryWantedDictionaryFiber
import Definitions.hex_f1.hex_90.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaQueryTime
import Definitions.hex_e0.hex_91.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryOversizeDimensions
import Definitions.hex_5f.hex_ff.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryMomentReporterBudget
import Definitions.hex_45.hex_57.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedControllerBudget
import Definitions.hex_cc.hex_43.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Definitions.hex_45.hex_ce.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernarySignedPreparationBudget
import Definitions.hex_d1.hex_e1.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryExtensionBudget
import Definitions.hex_54.hex_1f.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualPrefixRuntime
import Theorems.hex_8e.hex_6c.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualPrefixRuntime_endpoint_le_output
import Theorems.hex_94.hex_0a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalOversizeDimensions_partition_le_native
import Theorems.hex_e7.hex_f2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalOversizePrime_nativePrime_base_lower


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualPrefixRuntime
open Light Real Filter Asymptotics
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend
open WeightedGlobalEntropyRates WeightedGlobalDimensionBounds WeightedGlobalOversizePrime
open WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
open scoped BigOperators Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualPrefixRuntime
theorem _root_.solution {K m : ℕ} (hK : 0<K) (hgood : GoodBlock K m) :
    (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m):ℝ)≤
      17*(nativePrime K m:ℝ)/(partitionCap m:ℝ) :=by
  let P:=nativePrime K m
  let V:=(TernaryCoverLocal.fieldVertices (fixedLength m) P (fixedAlpha m)).card
  have hpN : 0<P:=(nativePrime_prime K m).pos
  have hp : 0<(P:ℝ):=by exact_mod_cast hpN
  have hR : 0<(partitionCap m:ℝ) :=by unfold partitionCap; positivity
  have hRM : (partitionCap m:ℝ)≤P :=by exact_mod_cast WeightedGlobalOversizeDimensions.partition_le_native hK m
  have hV : V≤outputSize m :=by
    have hh : V≤endpointSize m:=Finset.card_image_le
    exact hh.trans (endpoint_le_output hK hgood)
  have hcap : WeightedGlobalCoverCapParameters.sourceCap m P*P≤8*(P+V)+P :=by
    unfold WeightedGlobalCoverCapParameters.sourceCap
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hh:=Nat.div_mul_le_self (8*(P+V)+P-1) P
    change (8*(P+V)+P-1)/P*P≤_
    omega
  have hcapR : (WeightedGlobalCoverCapParameters.sourceCap m P:ℝ)*P≤9*(P:ℝ)+8*(outputSize m:ℝ) :=by
    have hc : (WeightedGlobalCoverCapParameters.sourceCap m P:ℝ)*P≤8*((P:ℝ)+V)+P :=by exact_mod_cast hcap
    have hv : (V:ℝ)≤outputSize m:=by exact_mod_cast hV
    linarith
  have hM : (outputSize m:ℝ)*(partitionCap m:ℝ)≤(P:ℝ)^2 :=by
    exact_mod_cast nativePrime_base_lower hK m
  have hprod:=mul_le_mul_of_nonneg_right hcapR hR.le
  have hpR:=mul_le_mul_of_nonneg_left hRM hp.le
  apply (le_div_iff₀ hR).mpr
  change (WeightedGlobalCoverCapParameters.sourceCap m P:ℝ)*(partitionCap m:ℝ)≤17*(P:ℝ)
  nlinarith only [hprod,hpR,hM,hp]
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualPrefixRuntime
