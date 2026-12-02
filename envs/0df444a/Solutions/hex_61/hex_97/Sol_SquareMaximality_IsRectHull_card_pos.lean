-- Prove2me | solution 1 for SquareMaximality.IsRectHull.card_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:12.720932+00:00
-- url     : https://prove2.me/submissions/b1355eac-2199-4bef-a066-6e002a9fbce6

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Theorems.hex_2c.hex_2d.Thm_SquareMaximality_IsRectHull_nonempty

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    0 < S.card := by
  exact Finset.card_pos.mpr hHull.nonempty
end IsRectHull
end SquareMaximality
