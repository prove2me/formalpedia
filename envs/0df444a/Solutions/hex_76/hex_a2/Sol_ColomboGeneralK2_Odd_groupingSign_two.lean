-- Prove2me | solution 1 for ColomboGeneralK2.Odd.groupingSign_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:22:15.875287+00:00
-- url     : https://prove2.me/submissions/2eabc7f0-24d7-45ba-8508-6d1f7e52bf09

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution : groupingSign 2 = -1 := by
  norm_num [groupingSign, Nat.choose]
end ColomboGeneralK2.Odd
