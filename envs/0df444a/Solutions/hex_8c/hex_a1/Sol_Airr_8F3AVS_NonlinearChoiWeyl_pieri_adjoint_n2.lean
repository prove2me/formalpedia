-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:37:10.266155+00:00
-- url     : https://prove2.me/submissions/2d646bed-9910-4922-a68e-fba854fd2b23

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (x y : Int) :
    (x + y) * (x + y) - x * y = x ^ 2 + x * y + y ^ 2 := by grind
