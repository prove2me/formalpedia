-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.hw_gram_min_eig_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:38:45.4454+00:00
-- url     : https://prove2.me/submissions/d1732e3d-727b-4ab6-870a-2e1bbe5bd0d0

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n k c_num c_den : Int) :
    n * n * c_den - (c_num + c_den) * k ≥ 0 ↔ c_num * k ≤ (n * n - k) * c_den := by
  grind
