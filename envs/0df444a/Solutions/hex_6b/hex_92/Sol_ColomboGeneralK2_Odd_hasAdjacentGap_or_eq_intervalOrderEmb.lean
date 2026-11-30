-- Prove2me | solution 1 for ColomboGeneralK2.Odd.hasAdjacentGap_or_eq_intervalOrderEmb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:33.676931+00:00
-- url     : https://prove2.me/submissions/08088d61-f55f-4a58-9434-2c1dfce68dd1

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_e1.hex_7a.Thm_ColomboGeneralK2_Odd_eq_intervalOrderEmb_of_not_hasAdjacentGap

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) :
    HasAdjacentGap e ∨
      ∃ (start : Nat) (h : start + (k + 1) ≤ n),
        e = intervalOrderEmb start h := by
  by_cases h : HasAdjacentGap e
  · exact Or.inl h
  · exact Or.inr (eq_intervalOrderEmb_of_not_hasAdjacentGap e h)
end ColomboGeneralK2.Odd
