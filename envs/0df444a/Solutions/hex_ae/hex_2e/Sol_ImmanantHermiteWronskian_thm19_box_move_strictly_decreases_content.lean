-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm19_box_move_strictly_decreases_content
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:37:03.989513+00:00
-- url     : https://prove2.me/submissions/fa6ecb96-a0c6-4bb7-a7f2-d24ff0e50068

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (i j iNew : Nat) (hj : 1 ≤ j) (hi : i ≤ iNew) :
    -(iNew : Int) < (j : Int) - (i : Int) := by
  omega
