-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:37:43.642355+00:00
-- url     : https://prove2.me/submissions/4af2e662-fd79-4d03-8343-efc58a8e6106

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (w x y z : Int) :
    (w + x + y + z) * (w * x * y + w * x * z + w * y * z + x * y * z) - w * x * y * z =
      w ^ 2 * x * y + w * x ^ 2 * y + w * x * y ^ 2 +
      w ^ 2 * x * z + w * x ^ 2 * z + w * x * z ^ 2 +
      w ^ 2 * y * z + w * y ^ 2 * z + w * y * z ^ 2 +
      x ^ 2 * y * z + x * y ^ 2 * z + x * y * z ^ 2 +
      3 * w * x * y * z := by
  grind
