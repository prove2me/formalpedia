-- Prove2me | solution 1 for ColomboGeneralK2.Odd.criticalSplit_matrixMinor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:41.032262+00:00
-- url     : https://prove2.me/submissions/96521805-ff16-424b-8975-e99f44864738

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Theorems.hex_de.hex_73.Thm_ColomboGeneralK2_Odd_matrixMinor_mul_nonneg

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {n k : Nat} (H B C : Matrix (Fin n) (Fin n) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C)
    (rows cols : Fin k ↪o Fin n) :
    0 ≤ matrixMinor H rows cols := by
  rw [hfactor]
  exact matrixMinor_mul_nonneg B C hB hC rows cols
end ColomboGeneralK2.Odd
