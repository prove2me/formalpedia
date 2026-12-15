-- Prove2me | solution 1 for LangtonsAnt.kd_nsmul_add
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:28.111913+00:00
-- url     : https://prove2.me/submissions/ff473622-98fe-4fc8-bb16-aad6d2ef4409

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam

open LangtonsAnt in
theorem solution (a b : Nat) (w : Cell) :
    Cell.nsmul (a + b) w = Cell.nsmul a w + Cell.nsmul b w := by
  apply Cell.ext
  · show ((a + b : Nat) : Int) * w.x = (a : Int) * w.x + (b : Int) * w.x
    rw [Int.natCast_add, Int.add_mul]
  · show ((a + b : Nat) : Int) * w.y = (a : Int) * w.y + (b : Int) * w.y
    rw [Int.natCast_add, Int.add_mul]
