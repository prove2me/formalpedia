-- Prove2me | solution 1 for ThreeSum.WeightedBankCanonical.sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:03:42.684175+00:00
-- url     : https://prove2.me/submissions/2e2f7f3e-3b69-4cfd-8f03-fc30f80510b0

import Definitions.hex_1e.hex_23.Def_Submission_Weighted_BankStageModel
import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
import Definitions.hex_26.hex_3d.Def_Submission_Weighted_BankCanonical
import Theorems.hex_db.hex_90.Thm_ThreeSum_WeightedBankCanonical_address_word
import Theorems.hex_e9.hex_0e.Thm_ThreeSum_TernaryAddresses_codes_strictly_sorted
import Theorems.hex_af.hex_17.Thm_ThreeSum_WeightedAddresses_codes_strictly_sorted


set_option autoImplicit false
open ThreeSum ThreeSum.WeightedBankCanonical
open ThreeSum.TernaryJointType ThreeSum.WeightedEnumeration
open ThreeSum.WeightedAddresses ThreeSum.WeightedBankEnumeration ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 2000000
namespace ThreeSum.WeightedBankCanonical
theorem _root_.solution (N T : ℕ) : ∀ j k, j<k → k<(codes N T).length →
    address ((enumeration N T).word j)<address ((enumeration N T).word k) := by
  intro j k hj hk
  change address (word N T j)<address (word N T k)
  rw [address_word (by omega),address_word hk]
  exact List.pairwise_iff_getElem.mp (codes_strictly_sorted N T) j k (by omega) hk hj
end ThreeSum.WeightedBankCanonical
