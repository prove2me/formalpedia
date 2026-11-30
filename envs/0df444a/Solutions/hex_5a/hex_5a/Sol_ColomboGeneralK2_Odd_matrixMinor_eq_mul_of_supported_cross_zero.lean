-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_supported_cross_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:27.517368+00:00
-- url     : https://prove2.me/submissions/e00083f6-9e4b-499e-8f07-63330c6dd679

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_0c.hex_e0.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_upperRight_zero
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
      (rows (Fin.castAdd (b + 1) (Fin.last a)))
      (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) = 0) :
    matrixMinor A rows cols =
      matrixMinor A (prefixOrderEmb rows) (prefixOrderEmb cols) *
      matrixMinor A (suffixOrderEmb rows) (suffixOrderEmb cols) := by
  have hindex :
      (Fin.castAdd (b + 1) (Fin.last a) : Fin ((a + 1) + (b + 1))) <
        Fin.natAdd (a + 1) (0 : Fin (b + 1)) := by
    change a < a + 1
    omega
  have habove :
      rows (Fin.castAdd (b + 1) (Fin.last a)) <
        S.lo (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) := by
    by_contra h
    have hlo : S.lo (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) ≤
        rows (Fin.castAdd (b + 1) (Fin.last a)) := le_of_not_gt h
    have hhi : rows (Fin.castAdd (b + 1) (Fin.last a)) ≤
        S.hi (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) :=
      le_trans (rows.monotone (le_of_lt hindex)) (hsupp _).2
    exact (ne_of_gt (S.entry_pos _ _ hlo hhi)) hcross
  apply matrixMinor_eq_mul_of_upperRight_zero A rows cols
  intro i j
  apply S.entry_zero
  left
  refine lt_of_le_of_lt (rows.monotone ?_)
    (lt_of_lt_of_le habove (S.lo_mono (cols.monotone ?_)))
  · change (i : Nat) ≤ a
    omega
  · change a + 1 ≤ a + 1 + (j : Nat)
    omega
end ColomboGeneralK2.Odd
