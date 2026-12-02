-- Prove2me | solution 1 for SquareMaximality.IsRectHull.isLatticeSquare_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:33.532626+00:00
-- url     : https://prove2.me/submissions/9c133b9a-a5d5-41e4-b9ca-847322bcf265

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Theorems.hex_fd.hex_6e.Thm_SquareMaximality_IsRectHull_isLatticeSquare_of_card

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s n : ℕ}
    (hHull : IsRectHull S a b r s)
    (hr : r = n) (hs : s = n)
    (hcard : S.card = n ^ 2) :
    IsLatticeSquare S n := by
  subst r
  subst s
  exact hHull.isLatticeSquare_of_card hcard
end IsRectHull
end SquareMaximality
