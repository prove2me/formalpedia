-- Prove2me | solution 1 for ThreeSum.WeightedAddresses.codes_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T06:28:29.147795+00:00
-- url     : https://prove2.me/submissions/5aa78603-9c58-408c-8e0d-23d8a4daa5e4

import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_22.hex_14.Def_Submission_Weighted_Enumeration
import Definitions.hex_fd.hex_96.Def_Submission_Weighted_Addresses
import Theorems.hex_e8.hex_89.Thm_ThreeSum_WeightedAddresses_codes_eq_map
import Theorems.hex_2e.hex_69.Thm_ThreeSum_TernaryAddresses_codes_eq_map
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_29.hex_ee.Thm_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_f4.hex_d2.Thm_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_82.hex_5e.Thm_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_46.hex_e5.Thm_ThreeSum_WeightedEnumeration_mem_digits
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] ThreeSum.WeightedEnumeration.mem_digits



set_option autoImplicit false
open ThreeSum ThreeSum.WeightedAddresses
open ThreeSum.WeightedEnumeration
namespace ThreeSum.WeightedAddresses
theorem _root_.solution (n t : ℕ) : (codes n t).length = (words n t).length := by
  simp [codes_eq_map]
end ThreeSum.WeightedAddresses
