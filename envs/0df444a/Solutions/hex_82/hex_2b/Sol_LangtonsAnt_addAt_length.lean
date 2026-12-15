-- Prove2me | solution 1 for LangtonsAnt.addAt_length
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:25.038897+00:00
-- url     : https://prove2.me/submissions/0c595c1f-7c3d-46c8-8ad5-e033cdb49371

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

open LangtonsAnt in
theorem solution (v : Cell) : ∀ (j : Nat) (l : List Cell), (addAt v j l).length = l.length
| 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | j + 1, x :: xs => by
    show (addAt v j xs).length + 1 = xs.length + 1
    rw [solution v j xs]
