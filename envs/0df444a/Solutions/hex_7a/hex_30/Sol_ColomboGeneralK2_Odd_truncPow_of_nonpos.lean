-- Prove2me | solution 1 for ColomboGeneralK2.Odd.truncPow_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:43.133025+00:00
-- url     : https://prove2.me/submissions/79a69886-cde8-4945-b081-1905d4c17974

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {p : Nat} {y : Real} (hy : y ≤ 0) :
    truncPow p y = 0 := by
  simp [truncPow, not_lt.mpr hy]
end ColomboGeneralK2.Odd
