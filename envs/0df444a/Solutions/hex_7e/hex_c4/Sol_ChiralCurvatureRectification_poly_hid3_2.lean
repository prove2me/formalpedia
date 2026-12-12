-- Prove2me | solution 2 for ChiralCurvatureRectification.poly_hid3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:36:04.829269+00:00
-- url     : https://prove2.me/submissions/bbe3c689-01db-4dad-a6ef-06c25edef103

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (s W : Int) :
    (s * s + 2 * (W * W)) ^ 3 - 27 * (s * s * s * s) * (W * W) =
    (W * W - s * s) * (8 * ((W * W) * (W * W)) + 19 * ((s * s) * (W * W)) +
      (s * s) * (W * W - s * s)) := by grind
