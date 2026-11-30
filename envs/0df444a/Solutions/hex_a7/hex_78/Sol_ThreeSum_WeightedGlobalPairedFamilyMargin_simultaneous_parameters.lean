-- Prove2me | solution 1 for ThreeSum.WeightedGlobalPairedFamilyMargin.simultaneous_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:14:25.720238+00:00
-- url     : https://prove2.me/submissions/f7cb0061-9e2f-4b9d-89a0-483ce8c96209

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d7.hex_cb.Def_Submission_Weighted_Global_TernaryPairedNativeDrift
import Definitions.hex_f2.hex_2f.Def_Submission_Weighted_Global_TernarySignedParameters
import Definitions.hex_b0.hex_7a.Def_Submission_Weighted_Global_TernaryPairedFamilyMargin
import Theorems.hex_76.hex_b6.Thm_ThreeSum_WeightedGlobalPairedFamilyMargin_family_fourth_eventually
import Theorems.hex_38.hex_5e.Thm_ThreeSum_WeightedGlobalSignedParameters_simultaneous_parameters


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalPairedFamilyMargin
open Filter Real WeightedGlobalOversizeOverhead WeightedGlobalOversizeRates WeightedGlobalOversizePrime
open WeightedGlobalEntropyRates WeightedGlobalLocalParameters WeightedGlobalCoverScale WeightedGlobalParameters
open scoped Topology
set_option maxHeartbeats 1000000
namespace ThreeSum.WeightedGlobalPairedFamilyMargin
theorem _root_.solution {K : ℕ} (hK : 100000000000000000000≤K)
    {κ : ℝ} (hκ : 0≤κ) (c d N : ℕ) :
    ∃ t m : ℕ, 0<t ∧ N≤m ∧ GoodBlock K m ∧
      overheadCharge (selectedMoment K) c d m<microAllowance K ∧
      WeightedGlobalSignedPadding.carryExponent m (2^t) κ<microAllowance K ∧
      (2*K).factorial*(2^t)^(2*K)<nativePrime K m ∧
      2*(2^t)<nativePrime K m ∧
      (9*(nativeFamily K m (selectedMoment K)).length)^4≤outputSize m := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (family_fourth_eventually (by omega : 16<K) (selectedMoment K))
  obtain ⟨t,m,ht,hm,hg,ho,hc,hminor,hp⟩ :=
    WeightedGlobalSignedParameters.simultaneous_parameters hK hκ c d (max N N₀)
  exact ⟨t,m,ht,(le_max_left N N₀).trans hm,hg,ho,hc,hminor,hp,
    hN₀ m ((le_max_right N N₀).trans hm)⟩
end ThreeSum.WeightedGlobalPairedFamilyMargin
