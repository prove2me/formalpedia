-- Prove2me | solution 1 for ThreeSum.WeightedBankStageModel.index_one_code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:44:09.62526+00:00
-- url     : https://prove2.me/submissions/049832e6-a673-498d-9144-9ecd3d334122

import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Definitions.hex_e4.hex_78.Def_Submission_ThreeSum_LightTernaryPass
import Definitions.hex_de.hex_2a.Def_Submission_ThreeSum_LightTernaryInversePass
import Definitions.hex_1e.hex_23.Def_Submission_Weighted_BankStageModel
import Theorems.hex_a2.hex_b4.Thm_ThreeSum_WeightedBankStageModel_lowerWord_one
import Theorems.hex_9a.hex_ef.Thm_ThreeSum_WeightedBankStageModel_index_spec
import Theorems.hex_ed.hex_5e.Thm_ThreeSum_SubsetAddress_IsMask_high
import Theorems.hex_9a.hex_55.Thm_ThreeSum_TernaryCodeSemantics_oneCode_eq_update


set_option autoImplicit false
open ThreeSum ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 3000000
namespace ThreeSum.WeightedBankStageModel
theorem _root_.solution {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (j : ℕ) (hj : j<n) :
    address (E.word (index E i 1 j))=
      LightTernaryCodes.oneCode (2*N) (high i) (address (E.word j)) := by
  rw [(index_spec E i 1 j hj).2,lowerWord_one,oneCode_eq_update]
end ThreeSum.WeightedBankStageModel
