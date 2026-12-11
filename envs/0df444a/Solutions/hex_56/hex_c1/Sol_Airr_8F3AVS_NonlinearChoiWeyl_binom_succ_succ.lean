-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.binom_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:34:40.423465+00:00
-- url     : https://prove2.me/submissions/b8ef0159-e001-48c0-9800-e9b255851e4e

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
