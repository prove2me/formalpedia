-- Prove2me | solution 1 for SquareMaximality.exists_isRectHull_of_card_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:39.132803+00:00
-- url     : https://prove2.me/submissions/7428877e-4ea0-468c-9eec-92cfeb78bcbe

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Theorems.hex_61.hex_97.Thm_SquareMaximality_IsRectHull_card_pos
import Theorems.hex_65.hex_f5.Thm_SquareMaximality_exists_isRectHull_of_nonempty

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (S : Finset Point) (hS : 0 < S.card) :
    ∃ a b : ℤ, ∃ r s : ℕ, IsRectHull S a b r s := by
  exact exists_isRectHull_of_nonempty S (Finset.card_pos.mp hS)
end SquareMaximality
