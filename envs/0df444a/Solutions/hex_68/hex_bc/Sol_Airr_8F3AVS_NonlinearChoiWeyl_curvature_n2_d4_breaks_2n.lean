-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.curvature_n2_d4_breaks_2n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:39:58.444366+00:00
-- url     : https://prove2.me/submissions/cc2d99fa-f6a2-4393-bbbc-00ae8eaa0a31

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    (9 - 2 * 4 : Int) = 1 ∧ 9 * 2 = 9 * (2 * (2 - 1)) := by decide
