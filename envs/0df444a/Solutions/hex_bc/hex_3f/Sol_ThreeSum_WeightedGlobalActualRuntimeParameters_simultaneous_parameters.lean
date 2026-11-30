-- Prove2me | solution 1 for ThreeSum.WeightedGlobalActualRuntimeParameters.simultaneous_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T23:46:33.694526+00:00
-- url     : https://prove2.me/submissions/ab3fdfd2-035c-44da-9d66-cc419efd06a8

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_ee.hex_1f.Def_Submission_Weighted_Global_TernaryActualSeedRuntime
import Definitions.hex_f2.hex_2f.Def_Submission_Weighted_Global_TernarySignedParameters
import Definitions.hex_e7.hex_6c.Def_Submission_Weighted_Global_TernaryActualRuntimeParameters
import Theorems.hex_81.hex_06.Thm_ThreeSum_WeightedGlobalActualRuntimeParameters_runtime_margin
import Theorems.hex_71.hex_3e.Thm_ThreeSum_WeightedGlobalPairedCollisionRate_simultaneous_parameters
import Theorems.hex_a7.hex_78.Thm_ThreeSum_WeightedGlobalPairedFamilyMargin_simultaneous_parameters
import Theorems.hex_38.hex_5e.Thm_ThreeSum_WeightedGlobalSignedParameters_simultaneous_parameters


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualRuntimeParameters
open WeightedGlobalActualPrefixRuntime WeightedGlobalActualSeedRuntime WeightedGlobalOversizePrime
open WeightedGlobalOversizeOverhead WeightedGlobalOversizeRates WeightedGlobalSignedPadding
set_option maxHeartbeats 2000000
namespace ThreeSum.WeightedGlobalActualRuntimeParameters
theorem _root_.solution {K : ℕ} (hK : 100000000000000000000≤K)
    {κ : ℝ} (hκ : 0≤κ) (c d N : ℕ) :
    ∃ t m : ℕ, 0<t ∧ N≤m ∧ GoodBlock K m ∧
      overheadCharge (selectedMoment K) c d m<microAllowance K ∧
      carryExponent m (2^t) κ<microAllowance K ∧
      (2*K).factorial*(2^t)^(2*K)<nativePrime K m ∧
      2*(2^t)<nativePrime K m ∧
      fullExponent K (selectedMoment K) c d m+microAllowance K+(1/1250000000:ℝ)<
        WeightedGlobalParameters.targetExponent:=by
  obtain ⟨t,m,ht,hN,hgood,hover,hcarry,hminor,hprime⟩:=
    WeightedGlobalSignedParameters.simultaneous_parameters hK hκ c d N
  exact ⟨t,m,ht,hN,hgood,hover,hcarry,hminor,hprime,runtime_margin hK c d hgood hover⟩
end ThreeSum.WeightedGlobalActualRuntimeParameters
