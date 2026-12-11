-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.a4_proj_2design_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:40:32.092031+00:00
-- url     : https://prove2.me/submissions/93fdd497-85af-46ef-9fd9-3e6e5fe5b485

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    checkA4Sym2Sym2 = true ∧ checkA4Sym2Det = true := by decide
