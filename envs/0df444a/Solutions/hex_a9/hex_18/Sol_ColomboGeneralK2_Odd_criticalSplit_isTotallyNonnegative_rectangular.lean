-- Prove2me | solution 1 for ColomboGeneralK2.Odd.criticalSplit_isTotallyNonnegative_rectangular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:09.534622+00:00
-- url     : https://prove2.me/submissions/2e6fa91b-aec2-4c51-9534-8e461e51b914

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Theorems.hex_b7.hex_41.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_mul

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r n c : Nat} (H : Matrix (Fin r) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    IsTotallyNonnegative H := by
  rw [hfactor]
  exact isTotallyNonnegative_mul B C hB hC
end ColomboGeneralK2.Odd
