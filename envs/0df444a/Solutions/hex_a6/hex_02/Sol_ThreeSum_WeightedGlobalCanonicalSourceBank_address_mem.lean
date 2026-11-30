-- Prove2me | solution 1 for ThreeSum.WeightedGlobalCanonicalSourceBank.address_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T16:06:17.485601+00:00
-- url     : https://prove2.me/submissions/50f7bf97-25bf-4887-bcac-779422af083b

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_a2.hex_75.Def_Submission_Weighted_Global_TernaryCanonicalTupleCodes
import Definitions.hex_38.hex_e1.Def_Submission_Weighted_Global_TernaryNativeBlockPairs
import Definitions.hex_53.hex_5c.Def_Submission_Weighted_Global_TernaryTupleDictionaryDecode
import Definitions.hex_ce.hex_c4.Def_Submission_Weighted_Global_DimensionBounds
import Definitions.hex_95.hex_4c.Def_Submission_Weighted_Global_LightTernaryPrefixSetup
import Definitions.hex_20.hex_8b.Def_Submission_Weighted_Global_TernaryCanonicalSourceBank
import Theorems.hex_2e.hex_69.Thm_ThreeSum_TernaryAddresses_codes_eq_map
import Theorems.hex_ce.hex_f4.Thm_ThreeSum_TernaryBankEnumeration_wordList_mem_words
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_19.hex_36.Thm_ThreeSum_TernaryNearEnumeration_codes_eq_map
import Theorems.hex_46.hex_85.Thm_ThreeSum_WeightedAddresses_code_eq_original
import Theorems.hex_e8.hex_89.Thm_ThreeSum_WeightedAddresses_codes_eq_map
import Theorems.hex_b6.hex_11.Thm_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_5c.hex_de.Thm_ThreeSum_WeightedBankEnumeration_wordList_mem_words
import Theorems.hex_90.hex_6f.Thm_ThreeSum_WeightedGlobalBank_mem_bank
import Theorems.hex_40.hex_c2.Thm_ThreeSum_WeightedNearEnumeration_codes_eq_map
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] ThreeSum.WeightedGlobalBank.mem_bank



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCanonicalSourceBank
open TernaryJointType TernaryCanonicalDictionaries WeightedGlobalRepeatedWords
open WeightedGlobalTupleDictionaryDecode TernaryCodeSemantics WeightedAddresses
open TernaryCoverLocal TernaryFixedDictionaries WeightedGlobalLocalParameters
attribute [local instance] Classical.propDecidable
variable {p m F r : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalCanonicalSourceBank
theorem _root_.solution {N T : ℕ} (w : TritWord N) (hw : WeightedGlobalBank.cacheCost w≤T) :
    address w∈codes N T := by
  rw [codes_eq_map]
  refine List.mem_map.mpr ⟨WeightedBankEnumeration.wordList w,
    (WeightedBankEnumeration.wordList_mem_words w).mpr (WeightedGlobalBank.mem_bank.mpr hw),?_⟩
  rw [WeightedAddresses.code_eq_original]
  rfl
end ThreeSum.WeightedGlobalCanonicalSourceBank
