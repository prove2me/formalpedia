-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_supported_subdiag_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:45.808664+00:00
-- url     : https://prove2.me/submissions/e335f91f-bf55-4f18-8376-0473fd123b2e

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_82.hex_72.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_lowerLeft_zero
import Theorems.hex_52.hex_b2.Thm_ColomboGeneralK2_Odd_DiagonalSupported_entry_pos


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin ((a + 1) + (b + 1)) ↪o Fin r)
    (cols : Fin ((a + 1) + (b + 1)) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hcross : A
      (rows (Fin.natAdd (a + 1) (0 : Fin (b + 1))))
      (cols (Fin.castAdd (b + 1) (Fin.last a))) = 0) :
    matrixMinor A rows cols =
      matrixMinor A (prefixOrderEmb rows) (prefixOrderEmb cols) *
      matrixMinor A (suffixOrderEmb rows) (suffixOrderEmb cols) := by
  have hindex :
      (Fin.castAdd (b + 1) (Fin.last a) : Fin ((a + 1) + (b + 1))) <
        Fin.natAdd (a + 1) (0 : Fin (b + 1)) := by
    change a < a + 1
    omega
  have hbelow : S.hi (cols (Fin.castAdd (b + 1) (Fin.last a))) <
      rows (Fin.natAdd (a + 1) (0 : Fin (b + 1))) := by
    by_contra h
    have hhi : S.hi (cols (Fin.castAdd (b + 1) (Fin.last a))) ≥
        rows (Fin.natAdd (a + 1) (0 : Fin (b + 1))) := le_of_not_gt h
    have hlo : S.lo (cols (Fin.castAdd (b + 1) (Fin.last a))) ≤
        rows (Fin.natAdd (a + 1) (0 : Fin (b + 1))) :=
      le_trans (hsupp _).1 (rows.monotone (le_of_lt hindex))
    exact (ne_of_gt (S.entry_pos _ _ hlo hhi)) hcross
  apply matrixMinor_eq_mul_of_lowerLeft_zero A rows cols
  intro i j
  apply S.entry_zero
  right
  exact lt_of_le_of_lt
    (S.hi_mono (cols.monotone (by
      change (j : Nat) ≤ a
      omega)))
    (lt_of_lt_of_le hbelow (rows.monotone (by
      change a + 1 ≤ a + 1 + (i : Nat)
      omega)))
end ColomboGeneralK2.Odd
