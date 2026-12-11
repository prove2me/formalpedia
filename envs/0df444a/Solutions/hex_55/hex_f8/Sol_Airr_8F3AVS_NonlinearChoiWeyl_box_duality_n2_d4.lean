-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.box_duality_n2_d4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:38:00.756729+00:00
-- url     : https://prove2.me/submissions/4aec4f82-89a3-4352-9531-79e1f5df28ef

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (x y : Int) :
    (x ^ 2 + x * y + y ^ 2) ^ 2 - (x * y) ^ 2 =
      (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) +
      (x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3) := by
  grind
