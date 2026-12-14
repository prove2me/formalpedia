-- Prove2me | solution 2 for ThreeSum.WeightedGlobalBank.mem_bank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:14.39317+00:00
-- url     : https://prove2.me/submissions/b7864962-753e-4d3c-b4a2-f789a34bb4b8

import Mathlib
import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost
import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_b6.hex_11.Thm_ThreeSum_WeightedBankEnumeration_mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.WeightedBankEnumeration.mem_bank


set_option autoImplicit false
open ThreeSum ThreeSum.WeightedGlobalBank
open TernaryJointType
set_option maxHeartbeats 120000
theorem solution {N T : ℕ} {R : TritWord N} : R∈bank N T ↔ cacheCost R≤T := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
