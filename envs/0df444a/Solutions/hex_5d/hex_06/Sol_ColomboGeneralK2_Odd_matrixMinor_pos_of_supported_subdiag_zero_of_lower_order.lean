-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_pos_of_supported_subdiag_zero_of_lower_order
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:22.705144+00:00
-- url     : https://prove2.me/submissions/c689869d-86f7-4dc4-9cfd-b3d583e6764b

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_b9.hex_3b.Thm_ColomboGeneralK2_Odd_proper_split_orders
import Theorems.hex_52.hex_70.Thm_ColomboGeneralK2_Odd_diagonalSupported_prefix_suffix
import Theorems.hex_6d.hex_b2.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_supported_subdiag_zero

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
      (cols (Fin.castAdd (b + 1) (Fin.last a))) = 0)
    (hIH : ∀ l : Nat, l < (a + 1) + (b + 1) →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols) :
    0 < matrixMinor A rows cols := by
  obtain ⟨hfirst, hsecond⟩ := diagonalSupported_prefix_suffix hsupp
  obtain ⟨hfirstOrder, hsecondOrder⟩ := proper_split_orders a b
  rw [matrixMinor_eq_mul_of_supported_subdiag_zero S rows cols hsupp hcross]
  exact mul_pos (hIH (a + 1) hfirstOrder _ _ hfirst)
    (hIH (b + 1) hsecondOrder _ _ hsecond)
end ColomboGeneralK2.Odd
