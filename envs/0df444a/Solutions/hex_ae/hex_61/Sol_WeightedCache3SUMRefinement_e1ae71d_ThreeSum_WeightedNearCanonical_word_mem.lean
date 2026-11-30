-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearCanonical.word_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:47:20.009329+00:00
-- url     : https://prove2.me/submissions/39bd6414-c5ef-42c8-9cbf-ff786023f2ae

import Definitions.hex_a2.hex_83.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearBankEnumeration
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_46.hex_48.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearPair
import Definitions.hex_70.hex_22.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearCanonical
import Theorems.hex_b8.hex_1a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearCanonical_wordList_word
import Theorems.hex_df.hex_f7.Thm_ThreeSum_TernaryEnumeration_mem_words
import Theorems.hex_c9.hex_a4.Thm_ThreeSum_TernaryNearBankEnumeration_wordList_admitted
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryNearEnumeration_mem_words
import Theorems.hex_a8.hex_66.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_mem_words
import Theorems.hex_4b.hex_40.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearBankEnumeration_wordList_admitted
import Theorems.hex_1b.hex_c2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_mem_words


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearCanonical
open ThreeSum.TernaryJointType ThreeSum.WeightedNearBankEnumeration ThreeSum.WeightedBankEnumeration
open ThreeSum.TernaryBank (Below)
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 2000000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearCanonical
theorem _root_.solution {N D j : ℕ} (Q : TritWord N)
    (hj : j<(WeightedNearEnumeration.words (wordList Q) D).length) :
    word Q D j∈nearWords Q D := by
  apply (WeightedNearBankEnumeration.wordList_admitted Q _).mp
  rw [wordList_word Q hj]
  exact (WeightedNearEnumeration.mem_words _ _ _).mp (List.getElem_mem hj)
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearCanonical
