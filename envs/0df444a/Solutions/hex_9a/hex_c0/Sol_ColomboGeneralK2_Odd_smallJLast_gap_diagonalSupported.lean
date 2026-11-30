-- Prove2me | solution 1 for ColomboGeneralK2.Odd.smallJLast_gap_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:54.691142+00:00
-- url     : https://prove2.me/submissions/ff0f17ca-e507-454c-8132-6284d303dd3c

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_d6.hex_95.Thm_ColomboGeneralK2_Odd_support_mem_of_entry_pos
import Theorems.hex_43.hex_bc.Thm_ColomboGeneralK2_Odd_smallJLast_gap_cols_eq

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsuper : ∀ t : Fin (n + 1),
      0 < A (rows t.castSucc) (cols t.succ))
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    DiagonalSupported S ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap)) := by
  rw [smallJLast_gap_cols_eq cols i hgap]
  intro t
  apply support_mem_of_entry_pos S
  change 0 < A (rows t.castSucc) (cols t.succ)
  exact hsuper t
end ColomboGeneralK2.Odd
