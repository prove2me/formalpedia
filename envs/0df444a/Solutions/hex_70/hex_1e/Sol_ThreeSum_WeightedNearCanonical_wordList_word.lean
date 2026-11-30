-- Prove2me | solution 1 for ThreeSum.WeightedNearCanonical.wordList_word
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:11:52.110795+00:00
-- url     : https://prove2.me/submissions/d3ad5c8f-10ca-4e52-9900-b74cc73faa0b

import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_44.hex_3c.Def_Submission_Weighted_NearPair
import Definitions.hex_de.hex_d0.Def_Submission_Weighted_NearCanonical
import Theorems.hex_3f.hex_ab.Thm_ThreeSum_TernaryBankEnumeration_wordList_fromList
import Theorems.hex_16.hex_97.Thm_ThreeSum_WeightedBankEnumeration_wordList_fromList


set_option autoImplicit false
open ThreeSum ThreeSum.WeightedNearCanonical
open ThreeSum.TernaryJointType ThreeSum.WeightedNearBankEnumeration ThreeSum.WeightedBankEnumeration
open ThreeSum.TernaryBank (Below)
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 2000000
namespace ThreeSum.WeightedNearCanonical
theorem _root_.solution {N D j : ℕ} (Q : TritWord N)
    (hj : j<(WeightedNearEnumeration.words (wordList Q) D).length) :
    wordList (word Q D j)=(WeightedNearEnumeration.words (wordList Q) D)[j] := by
  unfold word
  rw [dif_pos hj]
  exact wordList_fromList _ _ _
end ThreeSum.WeightedNearCanonical
