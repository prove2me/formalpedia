-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.a4_all_norm_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:40:15.509208+00:00
-- url     : https://prove2.me/submissions/f128586d-111d-46d3-a8cd-7e20bba6ee6c

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    A4_list.length = 12 ∧ A4_list.all (fun q => decide (q.normSq = 4)) = true := by decide
