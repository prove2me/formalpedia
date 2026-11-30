-- Prove2me | solution 1 for ColomboGeneralK2.Odd.isTotallyNonnegative_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:33.936358+00:00
-- url     : https://prove2.me/submissions/661c71d4-12fb-4416-9c8f-505544f1aa24

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Theorems.hex_de.hex_73.Thm_ColomboGeneralK2_Odd_matrixMinor_mul_nonneg

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r n c : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    IsTotallyNonnegative (B * C) := by
  intro k rows cols
  exact matrixMinor_mul_nonneg B C hB hC rows cols
end ColomboGeneralK2.Odd
