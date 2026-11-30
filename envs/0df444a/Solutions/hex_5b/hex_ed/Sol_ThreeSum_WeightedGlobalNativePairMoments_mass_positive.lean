-- Prove2me | solution 1 for ThreeSum.WeightedGlobalNativePairMoments.mass_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T15:22:25.255751+00:00
-- url     : https://prove2.me/submissions/73d46709-26ee-41fc-98a7-59996501fdff

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_7b.hex_3e.Def_Submission_Weighted_Global_LightTernaryMomentChannelFactory
import Definitions.hex_22.hex_53.Def_Submission_ThreeSum_TernaryPhysicalTensorChannels
import Definitions.hex_f2.hex_7a.Def_Submission_ThreeSum_TernaryPhysicalMomentSupport
import Definitions.hex_0f.hex_3b.Def_Submission_ThreeSum_TernaryPairedSupport
import Definitions.hex_fc.hex_b9.Def_Submission_Weighted_Global_TernaryNativePairMoments
import Theorems.hex_5f.hex_2d.Thm_ThreeSum_TernaryConvolution_factorial_pos


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalNativePairMoments
open Finset TernaryJointType
open scoped BigOperators
namespace ThreeSum.WeightedGlobalNativePairMoments
theorem _root_.solution {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (i : ℕ) :
    ∀ p : Pair S i, 0<mass S i p := by
  intro p
  exact TernaryConvolution.factorial_pos _
end ThreeSum.WeightedGlobalNativePairMoments
