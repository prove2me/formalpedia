-- Prove2me | solution 1 for ThreeSum.TernaryBankStageModel.index_two_code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:40:30.509893+00:00
-- url     : https://prove2.me/submissions/1d812153-6ae7-41ec-bea9-7813b705528d

import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Definitions.hex_e4.hex_78.Def_Submission_ThreeSum_LightTernaryPass
import Definitions.hex_de.hex_2a.Def_Submission_ThreeSum_LightTernaryInversePass
import Definitions.hex_87.hex_e7.Def_Submission_ThreeSum_TernaryBankStageModel
import Theorems.hex_03.hex_5f.Thm_ThreeSum_TernaryBankStageModel_lowerWord_two
import Theorems.hex_c2.hex_36.Thm_ThreeSum_TernaryBankStageModel_index_spec

set_option autoImplicit false
open ThreeSum ThreeSum.TernaryBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 3000000
namespace ThreeSum.TernaryBankStageModel
theorem _root_.solution {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (j : ℕ) (hj : j<n) : address (E.word (index E i 2 j))=address (E.word j) := by
  rw [(index_spec E i 2 j hj).2,lowerWord_two]
end ThreeSum.TernaryBankStageModel
